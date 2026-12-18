# ACL2 Verified Agent

A ReAct agent with ACL2/FTY-verified decision logic and fuel-bounded chat loops. Its live chat runtime connects to LLM providers and can dispatch ACL2 code through the HTTP MCP client.

## What is This?

This project demonstrates how to build AI agents with **formally verified decision logic**:

- **Proven Core Properties**: ACL2 proves permission implications, budget-safe transitions, and conditions that force the core to stop
- **Proven Correctness**: State transitions preserve invariants; context management preserves system prompts
- **Practical Integration**: LLM integration via local (LM Studio) or cloud (OpenAI) providers, code execution via MCP

## Features

- ✅ **FTY-typed agent state** with step counters, budgets, permissions, and conversation history
- ✅ **Permission model** with file access levels and code execution controls
- ✅ **Budget tracking** for tokens and time
- ✅ **Context management** with sliding window truncation that preserves system prompts
- ✅ **Bounded chat turns** use the agent state's max-steps and must-respond conditions
- ✅ **MCP 2.x integration** for ACL2 code execution with persistent ACL2 sessions (stateless `2026-07-28` Streamable HTTP; the ACL2 client connects directly to `acl2-mcp --http-port 8000`)
- ✅ **LLM integration** via Unsloth Desktop, LM Studio, OpenAI, or compatible providers
- ✅ **Cloud provider support** with OpenAI, custom endpoints (Anthropic, Azure planned)
- ✅ **Parinfer integration** to auto-fix unbalanced parens in LLM-generated code

**Verification boundary:** ACL2 proves properties of the actual per-turn and
interactive control loops for arbitrary typed provider, tool, and user-input
results modeled by the ACL2 oracle. The loops are admitted in logic with fuel;
their guards are not verified. The `:chat-loop` trusted raw bridge calls the
real integrations in place of the oracle model. The bridge, HTTP/MCP effects,
provider parsing, and cost estimates are not proved. Fuel bounds logical
iterations, not the wall-clock time of a blocked external call. The interactive
session defaults to 100,000 turns (`*default-chat-session-turn-limit*`).
The loop deducts provider-reported `usage.total_tokens` for each LLM call;
when successful responses omit valid usage, it estimates input and output
tokens from character counts. Usage is charged after the call, so a single
request can exceed the remaining budget. Failed calls without usage cannot be
accounted for precisely.

## Proven Properties

All theorems are in [verified-agent.lisp](src/verified-agent.lisp) unless noted otherwise.

The following loop theorems are in [chat-lib.lisp](src/chat-lib.lisp):

| Theorem | What It Proves |
|---------|----------------|
| `provider-tool-dispatch-requires-authorization` | The loop's dispatch predicate implies permission and budget authorization |
| `react-loop-with-provider-must-respond` | Every fuel-bounded turn returns a state requiring a response |
| `agent-state-p-of-react-loop-with-provider` | A turn preserves the agent-state type |
| `react-loop-with-provider-does-not-increase-token-budget` | A turn never increases token budget |
| `react-loop-with-provider-does-not-increase-time-budget` | A turn never increases time budget |
| `react-loop-with-provider-preserves-permissions` | A turn preserves file and execution permissions |
| `agent-state-p-of-interactive-chat-loop-with-provider-fueled` | A fueled session preserves the agent-state type |
| `interactive-chat-loop-does-not-increase-token-budget` | A session never increases token budget |
| `interactive-chat-loop-does-not-increase-time-budget` | A session never increases time budget |
| `interactive-chat-loop-preserves-permissions` | A session preserves file and execution permissions |

### Safety & Termination

| Theorem | What It Proves |
|---------|----------------|
| `permission-safety` | A permitted invocation satisfies the tool permission predicate |
| `can-invoke-tool-p-iff` | Full characterization of authorization in terms of access, execute, and both budgets |
| `prepare-react-step-authorizes-tool-call` | A tool-call preflight with no policy error satisfies permission and budget checks |
| `prepare-react-step-tool-call-has-error-iff` | Tool-call preflight errors exactly when authorization fails |
| `budget-bounds-after-deduct` | Budgets remain non-negative after deduction |
| `deduct-llm-token-cost-budget` | LLM token deductions saturate at zero |
| `deduct-tool-cost-exact-when-authorized` | Authorized tool costs are subtracted exactly |
| `deduct-tool-cost-does-not-increase-budgets` | Deduction never increases either budget |
| `termination-by-max-steps` | Reaching max-steps forces agent to respond |
| `prepare-react-step-step-counter` | Preparing a step increments the step counter exactly once |
| `remaining-steps-decreases-after-increment` | Step counter progress guarantees termination |
| `remaining-steps-decreases-after-prepare-react-step` | Prepared steps consume one unit of remaining fuel |
| `should-continue-implies-positive-remaining-steps` | Continuing requires positive remaining steps |
| `error-state-forces-must-respond` | Internal errors halt the agent |

### State Partitioning

| Theorem | What It Proves |
|---------|----------------|
| `continue-respond-partition-exclusive` | Exactly one of must-respond, should-continue, or satisfied with a non-terminal state holds |
| `step-increases-after-increment` | Step counter strictly increases each iteration |
| `prepare-react-step-final-answer-marks-done` | Final answers mark the agent done and force a response |

### Conversation Safety (tool results don't break the agent)

| Theorem | What It Proves |
|---------|----------------|
| `add-tool-result-preserves-error-state` | Tool results don't change internal error state |
| `add-tool-result-preserves-has-error-p` | Tool results don't affect error status |
| `add-tool-result-preserves-done` | Tool results don't change done flag |
| `complete-react-step-tool-call-adds-result` | Error-free tool calls record their result |
| `complete-react-step-preserves-state-unless-tool-call` | Non-tool or failed steps leave state unchanged |
| `add-assistant-msg-preserves-must-respond-p` | Assistant messages don't change termination status |

### Context Management ([context-manager.lisp](src/context-manager.lisp))

| Theorem | What It Proves |
|---------|----------------|
| `truncate-preserves-system-prompt` | System message survives context truncation |
| `truncate-to-fit-length-bound` | Truncated list never exceeds original length |
| `truncate-to-fit-fits` | Truncation produces a list fitting the token budget when the system prompt fits |
| `truncate-output-length-bound` | Tool-output truncation never exceeds `max-chars` |
| `drop-oldest-until-fit-is-sublist` | Dropped messages are a sublist of original |

### Type Preservation

Every `define` transition with `:returns (new-st agent-state-p)` automatically generates an `AGENT-STATE-P-OF-...` theorem (for example `AGENT-STATE-P-OF-REACT-STEP`, `AGENT-STATE-P-OF-DEDUCT-TOOL-COST`, and `AGENT-STATE-P-OF-INCREMENT-STEP`), so no hand-written duplicates are needed.

> **Note on error handling:** Tool execution errors are *not* internal errors—they are returned to the agent as messages so it can see and recover from them. The `add-tool-result-preserves-*` theorems prove this is safe. Only infrastructure failures (LLM unreachable, budget exhausted) halt the loop.

## Quick Start

### Prerequisites

- [VS Code](https://code.visualstudio.com/) with [Dev Containers extension](https://marketplace.visualstudio.com/items?itemName=ms-vscode-remote.remote-containers)
- [Docker](https://www.docker.com/)
- [LM Studio](https://lmstudio.ai/) (optional, for local LLM)
- [OpenAI API Key](https://platform.openai.com/api-keys) (optional, for cloud LLM)

### 1. Clone and Open in Dev Container

```bash
git clone https://github.com/YOUR_USERNAME/verified-agent.git
cd verified-agent
code .
# When prompted, click "Reopen in Container"
```

### 2. Certify the ACL2 Books

```bash
cd src
cert.pl verified-agent.lisp
```

### 3. acl2-mcp

No manual step is needed: VS Code launches `acl2-mcp` over **stdio**
automatically (the `mcp.servers` entry in `.devcontainer/devcontainer.json`).
It is the MCP server the AI assistant uses when working with ACL2 (19 tools:
`evaluate`, `prove`, `admit`, `check_syntax`, `include_book`, `certify_book`,
`parinfer`, session undo/checkpoints, etc.).

The dev container installs the `acl2-mcp` package (which builds the bundled
parinfer library) and provisions the ACL2 Jupyter kernelspec, since the
server runs ACL2 through the ACL2 Jupyter kernel. To do the same manually:

```bash
pip install -e 'acl2-mcp[dev]'
acl2-mcp-install                       # installs the ACL2 Jupyter kernelspec
```

Set `ACL2` and `ACL2_SYSTEM_BOOKS` if they are not already in the environment.

The dev container also links the image's `acl2-language` VS Code extension
(`/opt/acl2/vscode-extensions/acl2-language`) for ACL2 syntax highlighting and
the ACL2 events notebook renderer. Generated notebooks target the `acl2-sbcl`
kernelspec provisioned above (and `common-lisp_sbcl` for Common Lisp).

`make notebooks` converts changed `.lisp` files to notebooks and executes them
in place with `nbclient`, so saved outputs always match the current source.
Use `make execute-notebooks` to re-run existing notebooks without regenerating
them.

> The ACL2-side client (`src/mcp-client.lisp`, for an ACL2 agent that calls
> MCP itself) speaks MCP 2.x Streamable HTTP. Start `acl2-mcp` with its built-in
> HTTP listener; it serves the stateless `2026-07-28` protocol at `/mcp`:
>
> ```bash
> ACL2=/path/to/acl2/saved_acl2 \
> ACL2_SYSTEM_BOOKS=/path/to/acl2/books \
>   acl2-mcp --http-port 8000
> ```
>
> The listener binds to `127.0.0.1` by default. No `mcp-proxy` wrapper or
> initialization handshake is needed: each request carries the MCP 2.x `_meta`
> envelope and `mcp-*` headers directly. `mcp-connect` still calls the
> `start_session` tool to keep a persistent ACL2 session alive.

### 3a. ACL2 KG MCP (optional)

The vendored `acl2-kg-mcp` server (from
[wiki3-ai/acl2-kg-mcp](https://github.com/wiki3-ai/acl2-kg-mcp)) is
registered as a second stdio MCP server. It exposes ACL2 knowledge-graph
tools (`kg_stats`, `kg_search`, `kg_get_symbol`, `kg_get_notebook`,
`kg_get_include_book`, etc.) backed by a Weaviate database. It is ported to
the MCP 2.x `Server` API and shares the main `.venv` with `acl2-mcp`:

```bash
pip install -e 'acl2-kg-mcp[dev]' langchain-ollama
```

### ACL2 KG Browser

The KG browser provides notebook, symbol, and summary browsing and search.
It uses the same Weaviate database as `acl2-kg-mcp`. With the dependencies
above installed and Weaviate running, start it from the project root:

```bash
python utils/kg_browser.py
```

Open http://127.0.0.1:5000. The browser binds to localhost by default;
`--host` and `--port` change the listener. Set `WEAVIATE_HOST`,
`WEAVIATE_HTTP_PORT`, and `WEAVIATE_GRPC_PORT` to override the defaults
`host.docker.internal`, `8080`, and `50051`. Semantic search also requires
the Weaviate vectorizer described below.

The browser and its templates are adapted from
[pup](https://github.com/jimwhite/pup/tree/e9d7d9afb5a0af92b4a89d302842ea6bcfa221dc/scripts).

The KG data is **not** in this repo. It lives in the Weaviate data volume
(`weaviate_data`, ~14.5k notebooks / 507k cells / 403k symbols / 15k
summaries / 14k paper chunks / 210k ACL2 docs) created by the `wiki3-kg`
Weaviate container. Run Weaviate on the host (Docker Desktop) so the
container can reach it at `host.docker.internal:8080` (HTTP) and `:50051`
(gRPC). If the volume still exists on the machine that ran the ingestion
(for example a Mac Studio), export and restore it:

```bash
# On the machine that already has the volume:
docker run --rm -v weaviate_data:/data -v "$PWD":/backup alpine:3 \
    tar czf /backup/weaviate_data.tar.gz -C /data .

# On this machine: inspect the archive first. If every entry is under one
# top-level directory, add --strip-components=1 to the tar extraction below.
tar -tzf /path/to/weaviate-backup-20260303-full.tar.gz | head

docker volume create weaviate_data
docker run --rm \
    -v weaviate_data:/var/lib/weaviate \
    -v /path/to/backup-dir:/backup:ro \
    alpine:3 sh -c '
        tar -xzf /backup/weaviate-backup-20260303-full.tar.gz \
            -C /var/lib/weaviate --strip-components=1
        # macOS tar archives include AppleDouble resource-fork files (._*),
        # which Weaviate mistakes for LSM segment files; remove them.
        find /var/lib/weaviate -type f \( -name "._*" -o -name ".DS_Store" \) -delete
    '
```

The backup's single-node Raft state carries the original node ID
(`8279c03a47cc` for the 2026-03-03 backup). Start Weaviate with that same
`CLUSTER_HOSTNAME` so restored shards are assigned to this node; enable
one-node recovery so a changed Docker IP can heal automatically. Use
`RAFT_FORCE_ONE_NODE_RECOVERY=true` for the first start if the node ID
changed, then omit it on subsequent starts:

```bash
BACKUP_NODE_ID=8279c03a47cc   # original node ID from the backup's Raft state

docker rm -f weaviate_local 2>/dev/null || true
docker run -d --name weaviate_local \
    --hostname "$BACKUP_NODE_ID" \
    -p 8080:8080 -p 50051:50051 \
    -v weaviate_data:/var/lib/weaviate \
    -e CLUSTER_HOSTNAME="$BACKUP_NODE_ID" \
    -e RAFT_ENABLE_ONE_NODE_RECOVERY=true \
    -e RAFT_FORCE_ONE_NODE_RECOVERY=true \
    -e AUTHENTICATION_ANONYMOUS_ACCESS_ENABLED=true \
    -e QUERY_DEFAULTS_LIMIT=25 \
    -e PERSISTENCE_DATA_PATH=/var/lib/weaviate \
    -e ENABLE_MODULES=text2vec-ollama,generative-ollama \
    -e OLLAMA_API_ENDPOINT=http://host.docker.internal:11434 \
    cr.weaviate.io/semitechnologies/weaviate:latest
```

Verify shards are `READY` and objects are present:

```bash
curl -s http://localhost:8080/v1/schema/ACL2Notebook/shards
curl -s 'http://localhost:8080/v1/objects?class=ACL2Notebook&limit=1' | head -c 500
```

`DoclingPapers` semantic search and Weaviate's `text2vec-ollama` module also
need Ollama on the host at `host.docker.internal:11434` with the
`nomic-embed-text:latest` model:

```bash
ollama pull nomic-embed-text
```

Without Ollama, keyword search still works but semantic search falls back or
fails. With the restored 2026-03-03 KG, `kg_stats` should show roughly:
`ACL2Notebook` 14.5k, `ACL2Cell` 507.6k, `ACL2Symbol` 403k,
`ACL2Summary` 901.9k, `ACL2Docs` 210.9k, `DoclingPapers` 14.1k.

Check connectivity from the dev container:

```bash
curl -s http://host.docker.internal:8080/v1/.well-known/ready
curl -s http://host.docker.internal:11434/api/tags
```

To point at a Weaviate/Ollama instance on another machine (for example a
Mac Studio on the LAN), change `WEAVIATE_HOST` in the `acl2-kg-mcp` entry
in `.devcontainer/devcontainer.json`; the server uses the same host for
Ollama at port 11434. Then ask the assistant to run `kg_stats` to verify.

### 4. Run Interactive Demo (Unsloth Desktop on the host)

Unsloth Desktop runs on the host and exposes an OpenAI-compatible API at
`http://host.docker.internal:8888/v1`. Export the API key on the **host**
(never in the repo):

```bash
export UNSLOTH_API_KEY="..."       # e.g. in ~/.zshrc / ~/.bashrc on the host
export UNSLOTH_MODEL="model-id"    # optional; list ids with unsloth-list-models
```

`.devcontainer/devcontainer.json` forwards these into the container with
`${localEnv:UNSLOTH_API_KEY}` / `${localEnv:UNSLOTH_MODEL}` — only the
variable names are in the repo, and `.env`/`.env.*` are gitignored. Then in
ACL2:

```lisp
(include-book "chat-unsloth" :ttags all)
(unsloth-list-models state)   ; verify connectivity and list model ids
(chat-unsloth state)
```

Note: the interactive loop tries to connect to `acl2-mcp` over MCP 2.x HTTP at
`http://localhost:8000/mcp` for code execution; if `acl2-mcp --http-port 8000`
is not running it continues without code execution (see the note in step 3).

### 4a. Alternative: LM Studio

Start LM Studio with a model loaded, then in ACL2:

```lisp
(ld "chat.lisp")
(chat-setup)   ; discover the model and connect to ACL2-MCP (runtime only)
(chat "Hello!")
```

To run the fixed demonstration queries instead:

```lisp
(ld "chat-demo.lisp")
(chat-demo state)   ; all network I/O happens when this is invoked
```

### 4b. Alternative: Use OpenAI (Cloud Provider)

Export `OPENAI_API_KEY` on the host (forwarded into the container) and run:

```lisp
(ld "chat-openai.lisp")
(chat-openai state)
```

The model defaults to `gpt-5-mini`; change `*openai-model*` to use another model.

## Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    Verified Agent (ACL2)                        │
│  Proven: permission-safety, budget-bounds, termination          │
├─────────────────────────────────────────────────────────────────┤
│  ReAct Loop: LLM → parse action → verified preflight → MCP      │
├─────────────────────────────────────────────────────────────────┤
│  Context Manager: truncate-to-fit preserves system prompt       │
├─────────────────────────────────────────────────────────────────┤
│  Decision Functions: can-invoke-tool-p, must-respond-p          │
├─────────────────────────────────────────────────────────────────┤
│  FTY Types: agent-state, tool-spec, chat-message, error-kind    │
└─────────────────────────────────────────────────────────────────┘
                              │
                              │ MCP / HTTP
                              ▼
┌─────────────────────────────────────────────────────────────────┐
│  Runtime: LLM provider + optional HTTP MCP adapter               │
└─────────────────────────────────────────────────────────────────┘
```

## File Structure

```
verified-agent/
├── .devcontainer/
│   └── devcontainer.json       # Dev container config for ACL2 environment
├── .github/
│   └── copilot-instructions.md # AI assistant guidance
├── src/                        # ACL2 source files
│   ├── verified-agent.lisp     # Core: FTY types, decision functions, safety theorems
│   ├── context-manager.lisp    # Conversation history with truncation proofs
│   ├── llm-types.lisp          # FTY types for chat messages
│   ├── llm-client.lisp         # HTTP client for LM Studio
│   ├── llm-client-raw.lsp      # Raw Lisp JSON serialization
│   ├── http-json.lisp          # HTTP POST/GET with JSON
│   ├── http-json-raw.lsp       # Raw Lisp HTTP implementation
│   ├── mcp-client.lisp         # MCP JSON-RPC client
│   ├── mcp-client-raw.lsp      # Raw Lisp MCP serialization
│   ├── agent-runner.lisp       # One-shot wrapper over chat-lib
│   ├── chat-lib.lisp           # Provider loop with verified preflight
│   ├── parinfer-fixer.lisp     # Fix unbalanced parens in LLM output
│   ├── chat-demo.lisp          # Interactive demo (local LLM)
│   ├── chat-unsloth.lisp       # Interactive demo (Unsloth Desktop)
│   ├── chat-openai.lisp        # Interactive demo (OpenAI cloud)
│   └── Verified_Agent_Spec.md  # Full specification
├── acl2-mcp/                   # Python MCP server (updated upstream)
│   ├── acl2_mcp/
│   │   ├── __init__.py
│   │   ├── server.py           # MCP server (19 tools for ACL2)
│   │   ├── kernel_backend.py   # Jupyter-kernel transport for ACL2
│   │   └── provision.py        # parinfer build + kernelspec provisioning
│   ├── external/               # Vendored kernel sources + parinfer-rust
│   ├── tests/                  # Server test suite
│   ├── pyproject.toml
│   ├── setup.py
│   ├── MANIFEST.in
│   ├── README.md
│   ├── LICENSE
│   └── SECURITY.md
├── acl2-kg-mcp/                # ACL2 knowledge-graph MCP server (vendored)
│   ├── acl2_kg_mcp/
│   │   ├── server.py           # MCP 2.x tools + transports
│   │   └── weaviate_client.py  # Weaviate query helpers
│   ├── tests/
│   ├── pyproject.toml
│   ├── README.md
│   └── LICENSE
├── .gitignore
├── CLAUDE.md                   # Quick context for AI assistants
├── LICENSE                     # BSD 3-Clause
├── Makefile                    # Build automation
└── README.md                   # This file
```

## How It Works

### The Agent State

```lisp
(fty::defprod agent-state
  ((step-counter natp :default 0)
   (max-steps natp :default 100)
   (token-budget natp :default 10000)
   (time-budget natp :default 3600)
   (file-access natp :default 0)          ; 0=none, 1=read, 2=write
   (execute-allowed booleanp :default nil)
   (messages chat-message-list-p :default nil)
   (satisfaction natp :default 0)
   (done booleanp :default nil)
   (error-state error-kind-p :default '(:none)))
  :layout :list)
```

### Decision Logic

The agent decides what to do based on pure functions:

```lisp
;; Can we invoke this tool?
(can-invoke-tool-p tool st) = (tool-permitted-p tool st) 
                             AND (tool-budget-sufficient-p tool st)

;; Must we stop?
(must-respond-p st) = done OR has-error OR (step-counter >= max-steps)
                      OR (token-budget = 0) OR (time-budget = 0)
```

### Code Execution via MCP

The agent can execute ACL2 code through the MCP protocol:

```lisp
;; LLM writes code in markdown blocks
;; ```acl2
;; (+ 1 2 3)
;; ```

;; Agent extracts and executes via MCP
(mcp-acl2-evaluate conn "(+ 1 2 3)")  ; => "6"
```

### LLM Providers

The agent supports both local and cloud LLM providers:

| Provider | Description | Setup |
|----------|-------------|-------|
| Unsloth Desktop | OpenAI-compatible server on the host (`:8888`) | Load a model in Unsloth Desktop; export `UNSLOTH_API_KEY` on the host |
| Local (LM Studio) | Run models locally on your machine | Install LM Studio, load a model |
| OpenAI | Cloud-hosted GPT-4, GPT-3.5, etc. | Get API key from OpenAI |
| Custom | Any OpenAI-compatible API | Provide endpoint URL |

**Provider Configuration:**

```lisp
;; Unsloth Desktop reads UNSLOTH_API_KEY and UNSLOTH_MODEL from the environment
(ld "chat-unsloth.lisp")
(chat-unsloth state)

;; Local LM Studio (default)
(make-local-provider-config "model-name")

;; OpenAI
(make-openai-provider-config "sk-..." "gpt-4o-mini")

;; Custom OpenAI-compatible endpoint
(make-custom-provider-config "https://my-api.com/v1/chat/completions" 
                             "api-key" 
                             "model-name")
```

**Using a provider:**

```lisp
;; Single chat completion
(llm-chat-completion-with-provider config messages state)

;; Interactive chat loop
(interactive-chat-loop-with-provider agent-state config state)
```

### Parinfer: Fixing LLM Code Errors

LLMs often generate Lisp code with unbalanced parentheses, even though the indentation is correct. The agent uses [parinfer-rust](https://github.com/eraserhd/parinfer-rust) to automatically fix these errors before execution:

```lisp
;; LLM output (missing closing parens):
(defun factorial (n)
  (if (zp n)
      1
    (* n (factorial (1- n)

;; After parinfer fix:
(defun factorial (n)
  (if (zp n)
      1
    (* n (factorial (1- n)))))
```

Install parinfer-rust:
```bash
make install-parinfer  # Installs Rust + parinfer-rust from GitHub
make test-parinfer     # Verify installation
```

## Development

### Running Tests

```bash
# Certify all books
cd src && cert.pl verified-agent.lisp

# Run MCP server tests
cd acl2-mcp && python -m pytest
cd acl2-kg-mcp && python -m pytest   # Weaviate-backed tests skip if unavailable
```

### Starting MCP Server for Testing

```bash
# Provision parinfer + kernelspec once; VS Code launches acl2-mcp over stdio
# automatically via the mcp.servers entry in devcontainer.json
acl2-mcp-install

# Optional: serve MCP 2.x Streamable HTTP for the ACL2 mcp-client book
acl2-mcp --http-port 8000
```

## Design Philosophy

1. **Verify the decision logic, not the world** — ACL2 proves properties about how the agent *decides*, given any external responses
2. **FTY over STObj** — Cleaner types, auto-generated theorems, easier reasoning
3. **MCP for external tools** — Standard protocol for tool integration
4. **Keep verified core simple** — Complex I/O in external driver, proofs in ACL2
5. **Fix LLM output with parinfer** — Automatically correct unbalanced parens using indentation

## License

BSD 3-Clause License. See [LICENSE](LICENSE).

## Acknowledgments

- Built with [ACL2](https://www.cs.utexas.edu/users/moore/acl2/)
- LLM integration via [LM Studio](https://lmstudio.ai/)
- MCP implementation using [MCP Python SDK](https://github.com/modelcontextprotocol/python-sdk)
- Paren fixing via [parinfer-rust](https://github.com/eraserhd/parinfer-rust)

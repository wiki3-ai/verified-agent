# Copilot Instructions for ACL2 Verified Agent

## Project Overview

An ACL2/FTY-verified ReAct core and fuel-bounded chat loops with an executable provider/MCP runtime. Loop proofs model external results using the ACL2 oracle; the raw bridge and HTTP/MCP effects are trusted.

## Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    Verified Agent (ACL2)                        │
├─────────────────────────────────────────────────────────────────┤
│  Layer 5: Theorems                                              │
│  ├── permission-safety, budget-bounds-after-deduct              │
│  ├── termination-by-max-steps, continue-respond-partition       │
│  ├── conversation preservation theorems                         │
│  └── truncate-preserves-system-prompt                           │
├─────────────────────────────────────────────────────────────────┤
│  Layer 4: ReAct Loop with Conversation                          │
│  ├── prepare-react-step (state + authorization preflight)       │
│  ├── complete-react-step (record tool result)                   │
│  ├── react-step-with-conversation (pure composition)             │
│  └── remaining-steps (termination measure)                      │
├─────────────────────────────────────────────────────────────────┤
│  Layer 3: State Transitions                                     │
│  ├── increment-step, deduct-tool-cost                           │
│  ├── update-satisfaction, mark-done, set-error                  │
│  └── add-user-msg, add-assistant-msg, add-tool-result           │
├─────────────────────────────────────────────────────────────────┤
│  Layer 2: Context Management (context-manager.lisp)             │
│  ├── Token estimation (4 chars/token conservative)              │
│  ├── truncate-to-fit (sliding window, preserves system)         │
│  ├── truncate-output (head+tail for tool results)               │
│  └── add-message with automatic truncation                      │
├─────────────────────────────────────────────────────────────────┤
│  Layer 1: Pure Decision Functions                               │
│  ├── can-invoke-tool-p (permission + budget)                    │
│  ├── must-respond-p (termination conditions)                    │
│  └── should-continue-p (has budget, not satisfied)              │
├─────────────────────────────────────────────────────────────────┤
│  Layer 0: FTY Types                                             │
│  ├── agent-state, tool-spec, agent-action, error-kind           │
│  └── chat-role, chat-message, chat-message-list                 │
└─────────────────────────────────────────────────────────────────┘
                              │
                              │ provider HTTP + optional MCP HTTP
                              ▼
┌─────────────────────────────────────────────────────────────────┐
│                    Runtime Integrations                         │
├─────────────────────────────────────────────────────────────────┤
│  LLM provider    │  acl2-mcp (optional HTTP tool adapter)        │
└─────────────────────────────────────────────────────────────────┘
```

## Directory Structure

```
verified-agent/
├── src/                    # ACL2 source files
│   ├── verified-agent.lisp # Core types, decision functions, safety theorems
│   ├── context-manager.lisp# Conversation history with sliding window truncation
│   ├── llm-types.lisp      # FTY types for chat messages
│   ├── llm-client.lisp     # HTTP client for LM Studio
│   ├── llm-client-raw.lsp  # Raw Lisp JSON serialization
│   ├── http-json.lisp      # HTTP POST/GET with JSON
│   ├── http-json-raw.lsp   # Raw Lisp HTTP implementation
│   ├── mcp-client.lisp     # MCP JSON-RPC client
│   ├── mcp-client-raw.lsp  # Raw Lisp MCP serialization
│   ├── chat-lib.lisp       # Provider loop with verified preflight
│   ├── chat-unsloth.lisp   # Unsloth Desktop entry point
│   ├── agent-runner.lisp   # One-shot wrapper over chat-lib
│   ├── parinfer-fixer.lisp # Fix unbalanced parens in LLM output
│   └── chat-demo.lisp      # Interactive demo
├── acl2-mcp/               # Python MCP server for ACL2
│   ├── acl2_mcp/           # Python package
│   │   ├── __init__.py
│   │   └── server.py       # MCP server implementation
│   └── pyproject.toml      # Python project config
├── .devcontainer/          # Dev container config
└── .github/
    └── copilot-instructions.md
```

## Runtime Verification Boundary

- ACL2 proves transition properties and loop state and permission preservation, termination in the oracle model, nonincreasing budgets, and tool-dispatch authorization.
- `chat-lib.lisp` uses the `:chat-loop` raw bridge for external provider, tool, input, and cleanup operations. Its loop guards are not verified; external calls can block despite logical termination.
- The interactive session uses `*default-chat-session-turn-limit*` (100,000) independently of the per-turn step limit.
- `mcp-client.lisp` uses MCP 2.x Streamable HTTP (`2026-07-28`, stateless per-request envelope, no `Mcp-Session-Id`); VS Code separately launches acl2-mcp over stdio for the assistant, and the ACL2 agent needs `acl2-mcp --http-port 8000` only when code execution is enabled.
- Provider parsing, HTTP/MCP effects, raw bridge correspondence, and estimated costs are outside the ACL2 proofs. The loop deducts reported LLM `usage.total_tokens`, or estimates successful calls when usage is unavailable; deductions happen after calls, so budgets are not hard provider-side limits.

## Design Principles

1. **Verify the decision logic, not the world** — ACL2 proves properties about how the agent decides
2. **Keep the proof boundary explicit** — Pure transitions are certified; HTTP, provider parsing, and MCP effects stay in the runtime adapter
3. **FTY over STObj** — Cleaner types, auto-generated theorems, easier reasoning
4. **MCP for external tools** — acl2-mcp provides optional code execution through the ACL2 HTTP client
5. **Fix LLM output with parinfer** — Automatically correct unbalanced parens using indentation

## Key Files

| File | Purpose |
|------|---------|
| `verified-agent.lisp` | Main agent: FTY types, decision functions, safety theorems |
| `context-manager.lisp` | Conversation history with sliding window truncation |
| `llm-types.lisp` | FTY message types (chat-role, chat-message) |
| `llm-client.lisp` | HTTP client for LM Studio |
| `mcp-client.lisp` | MCP client with persistent ACL2 sessions |
| `chat-lib.lisp` | Provider runtime with verified preflight before MCP execution |
| `agent-runner.lisp` | One-shot wrapper over the shared chat runtime |
| `parinfer-fixer.lisp` | Parinfer integration for fixing LLM code output |
| `chat-demo.lisp` | Interactive ReAct demo with code execution |

## LLM Provider Configuration

The agent supports multiple LLM providers:

```lisp
;; Local (LM Studio - default)
(make-local-provider-config "model-name")

;; OpenAI (cloud)
(make-openai-provider-config "sk-your-api-key" "gpt-4o-mini")

;; Custom OpenAI-compatible endpoint
(make-custom-provider-config "https://api.example.com/v1/chat/completions" "api-key" "model")

;; Use provider in chat loop
(interactive-chat-loop-with-provider *initial-chat-state* config state)

;; Or single completion
(llm-chat-completion-with-provider config messages state)
```

LLM calls go to configured provider (default: LM Studio on host `http://host.docker.internal:1234/v1`).

## Permission Model

```lisp
;; File access levels (orthogonal to execute)
*access-none* = 0
*access-read* = 1  
*access-read-write* = 2

;; Decision functions
(tool-permitted-p tool st)        ; permission check
(tool-budget-sufficient-p tool st) ; budget check
(can-invoke-tool-p tool st)       ; permission AND budget
(must-respond-p st)               ; termination conditions
(should-continue-p st)            ; has budget, not satisfied
```

## Proven Safety Properties

- `permission-safety` — `can-invoke-tool-p → tool-permitted-p`
- `budget-bounds-after-deduct` — Budgets remain non-negative
- `termination-by-max-steps` — Agent halts within max-steps
- `truncate-preserves-system-prompt` — System message always preserved

## ACL2 File Conventions

- **Package declaration**: Every `.lisp` file starts with `(in-package "ACL2")`
- **File naming**: Descriptive names like `verified-agent.lisp`, `context-manager.lisp`
- **Helper lemmas**: Wrap with `(local ...)` to prevent export from book
- **Dependencies**: Use `(include-book "path/to/book")` for imports

## Key Build Commands

```bash
# Certify a specific book
cert.pl src/verified-agent.lisp

# Clean and recertify
rm -f src/*.cert src/*.cert.out src/*.lx64fsl && cert.pl src/verified-agent.lisp
```

## Critical ACL2 Patterns

### FTY Case Macros Require Variables

```lisp
;; WRONG - causes macro expansion error
(chat-role-case (chat-message->role msg) :system ...)

;; CORRECT - bind to variable first
(let ((role (chat-message->role msg)))
  (chat-role-case role :system ...))
```

### Guard Verification with Type-Prescription

```lisp
;; Return-type theorems need :type-prescription for guard verification
(defthm natp-of-my-fn
  (natp (my-fn x))
  :rule-classes (:rewrite :type-prescription))

;; Then disable definition in caller's guard hints
(defun caller (x)
  (declare (xargs :guard-hints (("Goal" :in-theory (disable my-fn)))))
  ...)
```

### Theory Control

```lisp
;; Disable rules that cause loops, enable at specific subgoals
:hints (("Goal" :in-theory (e/d (foo) (bar)))
        ("Subgoal *1/3" :in-theory (enable bar)))
```

## Common Predicates

- `(natp x)` - natural number, `(zp x)` - zero predicate
- `(true-listp l)` - proper list, `(stringp s)` - string
- `(consp x)` - non-empty list, `(endp x)` - end of list
- `(booleanp x)` - boolean, `(symbolp x)` - symbol

## Development Workflow

1. Write functions and theorems in `.lisp` file
2. Test interactively with acl2-mcp tools
3. If proof fails, check "key checkpoints" in output
4. Add local helper lemmas as stepping stones
5. Run `cert.pl file.lisp` to verify

## Testing with acl2-mcp

The vendored `acl2-mcp/` is the upstream package (from jimwhite/acl2-mcp, the
`acl2-mcp` submodule of acl2-jupyter's `context/` directory). It runs ACL2
through the ACL2 Jupyter kernel and bundles the kernel sources plus
parinfer-rust, so the kernelspec must be provisioned once:

```bash
# Install the package (builds parinfer) and provision the kernelspec
pip install -e 'acl2-mcp[dev]'
acl2-mcp-install

# Run the MCP server test suite
cd acl2-mcp && python -m pytest
```

The MCP server is used over **stdio** by default: VS Code launches it
automatically via the `mcp.servers` entry in `.devcontainer/devcontainer.json`,
so you can call its tools directly when working with ACL2. The ACL2-side
`mcp-client.lisp` book (for ACL2 code calling MCP itself) speaks MCP 2.x
Streamable HTTP (`2026-07-28`, stateless per-request, no `Mcp-Session-Id`).
Start the HTTP listener directly when needed:

```bash
acl2-mcp --http-port 8000    # serves http://127.0.0.1:8000/mcp
```

No `mcp-proxy` wrapper is required.

```lisp
;; In ACL2, use MCP functions
(mcp-acl2-evaluate conn "(+ 1 2)")           ; => 3
(mcp-acl2-admit conn "(defun foo (x) x)")    ; test without saving
(mcp-acl2-prove conn "(defthm ...)")         ; prove theorem
```

Newer server tools (19 total) include `parinfer`, `query_event`,
`verify_guards`, `include_book`, `undo`, `save_checkpoint`,
`restore_checkpoint`, `get_world_state`, and `export_session_code`. The
server sets MCP `isError` on failures; `src/mcp-client-raw.lsp` maps that to
the ACL2 client's error string.

## Parinfer Integration

The agent uses [parinfer-rust](https://github.com/eraserhd/parinfer-rust) to fix unbalanced parentheses in LLM-generated code. Parinfer's "indent mode" infers correct parentheses from indentation, which is ideal since LLMs typically get indentation right but parens wrong.

```bash
# Install parinfer-rust
make install-parinfer

# Test installation
make test-parinfer

# Manual usage
echo '(defun foo (x)
  (+ x 1' | parinfer-rust -m indent --lisp-block-comments
# Output: (defun foo (x)
#           (+ x 1))
```


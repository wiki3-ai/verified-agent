# CLAUDE.md - Context for AI Assistants

This is the ACL2 Verified Agent project - a formally verified ReAct agent in ACL2.

## Quick Reference

### What This Is
- Formally verified AI agent decision logic in ACL2
- Uses FTY types for clean type definitions
- Integrates with LLMs via local (LM Studio) or cloud (OpenAI) providers
- Executes code via MCP protocol
- Auto-fixes LLM paren errors with parinfer

### Key Commands
```bash
# Certify the main book
cd src && cert.pl verified-agent.lisp

# Run interactive demo (Unsloth Desktop on the host; key from UNSLOTH_API_KEY)
acl2
(ld "chat-unsloth.lisp")
(unsloth-list-models state)
(chat-unsloth state)

# Run interactive chat (requires LM Studio; runtime-only model/MCP discovery)
acl2
(ld "chat.lisp")
(chat-setup)
(chat "Hello!")

# Or run the fixed query demo
(ld "chat-demo.lisp")
(chat-demo state)

# Run with OpenAI (cloud provider; reads OPENAI_API_KEY at runtime)
acl2
(ld "chat-openai.lisp")
(chat-openai state)

# Refresh and execute notebooks after source changes
make notebooks

# Install parinfer for fixing LLM code
make install-parinfer
make test-parinfer

# Install/update the acl2-mcp package and its ACL2 Jupyter kernelspec
make install-deps
make install-mcp-kernel
make test
```

### LLM Provider Configuration
```lisp
;; Unsloth Desktop on host (API key read from UNSLOTH_API_KEY, never in repo)
(make-unsloth-provider-config "api-key" "model-name")

;; Local (LM Studio)
(make-local-provider-config "model-name")

;; OpenAI
(make-openai-provider-config "sk-..." "gpt-4o-mini")

;; Custom OpenAI-compatible
(make-custom-provider-config "https://api.example.com/v1/chat/completions" "api-key" "model")
```

### File Locations
- **Source code**: `src/`
- **Main agent**: `src/verified-agent.lisp`
- **Parinfer fixer**: `src/parinfer-fixer.lisp`
- **MCP server**: `acl2-mcp/acl2_mcp/server.py` (19 tools, Jupyter-kernel transport)
- **Spec**: `src/Verified_Agent_Spec.md`
- **Copilot instructions**: `.github/copilot-instructions.md`

### acl2-mcp Notes
- Vendored from https://github.com/jimwhite/acl2-mcp (the `acl2-mcp`
  submodule of https://github.com/jimwhite/acl2-jupyter/tree/main/context).
- Runs ACL2 through the ACL2 Jupyter kernel (`acl2_mcp/kernel_backend.py`);
  run `acl2-mcp-install` once to provision the `acl2`/`acl2-sbcl` kernelspec.
- `pip install -e 'acl2-mcp[dev]'` builds the bundled parinfer-rust library.
- VS Code launches it over **stdio** (the `mcp.servers` entry in
  `devcontainer.json`) for the AI assistant to use when working with ACL2.
- The ACL2-side client book (`src/mcp-client.lisp`) uses MCP 2.x Streamable
  HTTP (`2026-07-28`): stateless per-request POST with the `_meta` envelope
  and `mcp-protocol-version`/`mcp-method`/`mcp-name` headers, with no
  initialize handshake or `Mcp-Session-Id`. Start the server's HTTP listener
  directly with `acl2-mcp --http-port 8000` (default endpoint
  `http://127.0.0.1:8000/mcp`); no `mcp-proxy` is needed. `mcp-connect`
  additionally calls the `start_session` tool for a persistent ACL2 session.
- Tool results set MCP `isError` on failures; `mcp-client-raw.lsp` maps that
  to the ACL2 client's error string.

### Proven Properties
1. `permission-safety` - Can't invoke tools without permission
2. `budget-bounds-after-deduct` - Budgets stay non-negative
3. `termination-by-max-steps` - Agent halts within max-steps
4. `truncate-preserves-system-prompt` - System message survives truncation

### Important Patterns
- Use `(let ((var (accessor obj))) (case-macro var ...))` for FTY case macros
- Include `:type-prescription` for return-type theorems used in guards
- Use `(local ...)` for helper lemmas

### Parinfer Integration
The agent uses parinfer-rust to fix unbalanced parens in LLM output:
```bash
# Example: LLM generates code with missing parens
echo '(defun foo (x)
  (+ x 1' | parinfer-rust -m indent --lisp-block-comments
# Output: (defun foo (x)
#           (+ x 1))
```

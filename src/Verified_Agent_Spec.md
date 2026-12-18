# Verified Agent Specification

**Version:** 1.5 (original document)
**Original date:** December 31, 2025
**Last reviewed:** December 16, 2026
**Implementation:** `verified-agent.lisp` in this directory

> **Current status (December 16, 2026):** This document contains historical
> design notes from earlier phases. The supported runtime is `chat-lib.lisp`
> with `chat-unsloth.lisp` as the Unsloth entry point; `agent-runner.lisp` is a
> one-shot wrapper over that runtime. ACL2 proves transition and fuel-bounded
> loop properties against oracle-modeled external responses, not provider
> parsing or HTTP/MCP effects. Treat
> phase plans and examples below as historical unless they match the current
> source files.

## Overview

An ACL2/FTY-verified ReAct decision core and fuel-bounded chat loops with an executable LLM/MCP runtime. Loop proofs quantify over arbitrary typed oracle-modeled external responses; the external services and raw adapters are trusted.

### Design Philosophy

1. **Verify the decision logic, not the world** — ACL2 proves properties about how the agent decides, given any external responses
2. **FTY over STObj** — Cleaner types, auto-generated theorems, easier reasoning
3. **No SMTLink required** — Pure ACL2 proofs; SMTLink available for future complex numeric properties
4. **MCP for external tools** — ACL2-MCP provides optional code execution and LLM providers are accessed externally through HTTP adapters

---

## Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    Verified Agent (ACL2)                        │
├─────────────────────────────────────────────────────────────────┤
│  Layer 5: Theorems                                              │
│  ├── permission-safety, can-invoke-tool-p-iff                   │
│  ├── budget-bounds-after-deduct, exact deduction theorems       │
│  ├── termination-by-max-steps, continue-respond-partition       │
│  ├── prepare/complete React postconditions                      │
│  ├── conversation preservation theorems                         │
│  └── truncate-preserves-system-prompt, truncate-to-fit-fits     │
├─────────────────────────────────────────────────────────────────┤
│  Layer 4: ReAct Loop with Conversation                          │
│  ├── prepare-react-step (preflight + assistant message)          │
│  ├── complete-react-step (record tool result)                   │
│  ├── react-step-with-conversation (pure composition)            │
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
│  LLM provider     │  acl2-mcp via HTTP (optional tool adapter)  │
└─────────────────────────────────────────────────────────────────┘
```

---

## Runtime Components

### Supported Runtime Path

1. `chat-unsloth.lisp` reads `UNSLOTH_API_KEY` and `UNSLOTH_MODEL` from the environment, then calls `interactive-chat-loop-with-provider`.
2. `chat.lisp` provides the LM Studio-style interactive interface: `(chat-setup)` discovers a model and connects to ACL2-MCP at runtime, then `(chat "...")` sends messages. Loading or certifying a book performs no network I/O.
3. `chat-lib.lisp` sends the current conversation to the configured provider and extracts an ACL2 code fence as a `:tool-call`; responses without a code fence are `:final-answer` actions.
4. `prepare-react-step` records the assistant response, increments the per-turn step, and applies the verified permission/budget transition.
5. The runtime calls ACL2-MCP over HTTP only when preparation returns no agent error. This HTTP client is separate from VS Code's stdio MCP connection.
6. `complete-react-step` records the MCP result, then the loop continues until the final-answer action or the agent's stop conditions. Exhausted budgets/steps are recorded with `:resource-exhausted` / `:max-iterations`.

The actual per-turn loop and fueled interactive loop are in ACL2 logic. Their measures prove termination in the oracle model; theorems establish state and permission preservation, a per-turn must-respond result, nonincreasing token and time budgets, and authorization for the loop's tool-dispatch predicate. The interactive loop defaults to 100,000 turns. Guards on these loops are not verified. The `:chat-loop` raw bridge, provider parsing, and HTTP/MCP effects remain trusted; external calls may block despite logical termination. Tool costs are fixed estimates. The loop deducts provider-reported `usage.total_tokens`, or estimates successful calls without valid usage from input and output character counts. Deductions happen after the request, so one call can exceed the remaining budget; failed calls without usage cannot be charged precisely.

### File Overview

| File | Purpose | Status |
|------|---------|--------|
| `verified-agent.lisp` | Core types, decision functions, safety theorems | ✅ Certified |
| `context-manager.lisp` | Conversation history with sliding window truncation | ✅ Certified |
| `llm-types.lisp` | FTY types for chat messages (role, message, list) | ✅ Certified |
| `llm-client.lisp` | HTTP client for OpenAI-compatible chat completions | ACL2 book certified |
| `mcp-client.lisp` | HTTP MCP client for ACL2 code execution | ACL2 book certified |
| `chat-lib.lisp` | Fuel-bounded provider and interactive loops with oracle-modeled effects | ACL2 loop properties certified; raw bridge and external effects trusted |
| `chat.lisp` | Interactive LM Studio-style interface (`chat-setup`, `chat`) | ACL2 book certified |
| `chat-unsloth.lisp` | Unsloth Desktop entry point and model listing | ACL2 book certified |
| `chat-openai.lisp` | OpenAI cloud entry point (reads `OPENAI_API_KEY` at runtime) | ACL2 book certified |
| `chat-demo.lisp` | Runnable fixed-query demo (`chat-demo` / `run-chat-demo`) | ACL2 book certified |
| `agent-runner.lisp` | One-shot wrapper over `chat-lib.lisp` | ACL2 book certified |

### agent-runner.lisp

Compatibility entry point that delegates to the shared provider loop:

```lisp
;; Main entry point - run a code execution agent
(run-code-agent "Compute factorial of 5" "qwen/qwen3-coder-30b" state)
```

`run-code-agent` initializes a local-provider config and MCP connection, then calls `chat-turn-with-provider`. The step loop, parser, and tool adapter live in `chat-lib.lisp`; there is no separate `agent-step` implementation.

**Tool Call Format:**
The current provider runtime treats one ACL2 code fence as one `acl2-evaluate` tool call:

````markdown
To evaluate an expression:
```acl2
(+ 1 2 3)
```

To define a function:
```acl2
(defun factorial (n)
  (if (zp n) 1 (* n (factorial (1- n)))))
```

To prove a theorem:
```lisp
(defthm plus-comm (equal (+ a b) (+ b a)))
```
````

**Runtime State:**
```lisp
(fty::defprod runtime-state
  ((agent agent-state-p)      ; agent conversation and control state
  (mcp-conn t)               ; HTTP MCP connection
   (model-id stringp)))       ; LLM model identifier
```

### mcp-client.lisp

MCP JSON-RPC client for ACL2 code execution via the acl2-mcp server.

**Key Functions:**
- `mcp-connect` — Connect to an MCP 2.x HTTP endpoint and start a persistent ACL2 session
- `mcp-acl2-evaluate` — Evaluate ACL2 expression
- `mcp-acl2-admit` — Test if definition is valid
- `mcp-acl2-prove` — Attempt theorem proof

**Implementation Notes:**
- Uses raw Lisp bridge (`mcp-client-raw.lsp`) for JSON serialization
- MCP 2.x (`2026-07-28`) is stateless per request: each POST carries `_meta`
  with the protocol version and client capabilities plus
  `mcp-protocol-version`, `mcp-method`, and `mcp-name` headers; there is no
  initialize handshake or `Mcp-Session-Id`
- The persistent ACL2 session ID is kept in the `mcp-connection` and passed as
  the `session_id` tool argument, separate from the stateless MCP transport
- **SBCL Inlining Bug:** Must use `(declaim (notinline ...))` for stub functions
  to prevent SBCL from inlining the stub's NIL return into compiled callers

---

## Type Definitions

### error-kind (deftagsum)

Structured error states for rich error handling and recovery reasoning.

| Variant | Fields | Purpose |
|---------|--------|---------|
| `:none` | — | No error |
| `:resource-exhausted` | — | Budget depleted |
| `:precondition-failed` | `reason: stringp` | Tool precondition not met |
| `:tool-error` | `tool-name: symbolp`, `message: stringp` | External tool failure |
| `:max-iterations` | — | Step limit reached |

### tool-spec (defprod)

Describes a tool's requirements and costs.

| Field | Type | Default | Description |
|-------|------|---------|-------------|
| `name` | `symbolp` | — | Tool identifier |
| `required-access` | `natp` | 0 | File access level (0=none, 1=read, 2=write) |
| `requires-execute` | `booleanp` | nil | Needs code execution permission |
| `token-cost` | `natp` | 0 | Estimated token consumption |
| `time-cost` | `natp` | 0 | Estimated time (seconds) |

### agent-state (defprod)

Core agent state tracking resources, permissions, and status.

| Field | Type | Default | Description |
|-------|------|---------|-------------|
| `step-counter` | `natp` | 0 | Current iteration |
| `max-steps` | `natp` | 100 | Maximum allowed iterations |
| `token-budget` | `natp` | 10000 | Remaining token budget |
| `time-budget` | `natp` | 3600 | Remaining time (seconds) |
| `file-access` | `natp` | 0 | Granted file access level |
| `execute-allowed` | `booleanp` | nil | Code execution permitted |
| `satisfaction` | `natp` | 0 | Goal satisfaction (0-100) |
| `done` | `booleanp` | nil | Agent has completed |
| `error-state` | `error-kind-p` | `(:none)` | Current error state |
| `messages` | `chat-message-list-p` | nil | Conversation history |
| `max-context-tokens` | `natp` | 8000 | Context window limit |
| `system-prompt` | `stringp` | "" | System prompt text |

### agent-action (deftagsum)

Actions the agent can take.

| Variant | Fields | Purpose |
|---------|--------|---------|
| `:tool-call` | `tool-name: symbolp`, `query: stringp` | Invoke external tool |
| `:final-answer` | `answer: stringp` | Return result to user |
| `:no-action` | — | Skip iteration (internal) |

---

## Decision Functions

### Permission Model

```
can-invoke-tool-p = tool-permitted-p ∧ tool-budget-sufficient-p

tool-permitted-p = (required-access ≤ granted-access) 
                 ∧ (¬requires-execute ∨ execute-allowed)

tool-budget-sufficient-p = (token-cost ≤ token-budget) 
                         ∧ (time-cost ≤ time-budget)
```

### Termination Conditions

```
must-respond-p = done 
               ∨ has-error-p 
               ∨ (step-counter ≥ max-steps)
               ∨ (token-budget = 0)
               ∨ (time-budget = 0)

should-continue-p = ¬must-respond-p ∧ (satisfaction < threshold)
```

### State Partition (Proven)

At any point, exactly one of these holds:
1. `must-respond-p` — Agent must stop and respond
2. `should-continue-p` — Agent should take another step
3. `satisfaction ≥ threshold` — Goal achieved

---

## Proven Properties

### Safety Theorems

| Theorem | Statement | Significance |
|---------|-----------|--------------|
| `permission-safety` | `can-invoke-tool-p → tool-permitted-p` | Tool invocation implies permission |
| `can-invoke-tool-p-iff` | Authorization iff access, execute, and both budget checks pass | Complete decision characterization |
| `prepare-react-step-authorizes-tool-call` | Error-free preflight implies `can-invoke-tool-p` | Preflight safety |
| `prepare-react-step-tool-call-has-error-iff` | Preflight errors iff authorization fails | Exact blocking behavior |
| `budget-bounds-after-deduct` | Budgets remain `natp` after deduction | No negative budgets |
| `deduct-tool-cost-exact-when-authorized` | Authorized costs subtract exactly | Budget accounting |
| `deduct-tool-cost-does-not-increase-budgets` | Budgets never increase | Monotonicity |
| `error-state-forces-must-respond` | `has-error-p → must-respond-p` | Errors halt processing |

### Termination Theorems

| Theorem | Statement | Significance |
|---------|-----------|--------------|
| `termination-by-max-steps` | `step-counter ≥ max-steps → must-respond-p` | Bounded iterations |
| `step-increases-after-increment` | Step counter strictly increases | Progress guarantee |
| `prepare-react-step-step-counter` | Prepared step increments once | Step accounting |
| `remaining-steps-decreases-after-increment` | Measure decreases | Termination measure |
| `remaining-steps-decreases-after-prepare-react-step` | Prepared step consumes fuel | Termination measure |
| `should-continue-implies-positive-remaining-steps` | Continuing requires fuel | No continue at zero |
| `continue-respond-partition-exclusive` | Exactly one of respond/continue/satisfied | Disjoint state partition |
| `prepare-react-step-final-answer-marks-done` | Final answer marks done | Response guarantee |

### Preservation Theorems

All state transitions preserve `agent-state-p` via the `AGENT-STATE-P-OF-...` theorems generated automatically by `define`/FTY (for example `AGENT-STATE-P-OF-REACT-STEP`), so no manually duplicated preservation theorems are needed.

### Conversation Preservation Theorems

Adding messages only changes the `:messages` field, preserving control flow:
- `add-assistant-msg-preserves-must-respond-p` — Conversation doesn't affect termination
- `add-tool-result-preserves-has-error-p` — Tool results don't affect errors
- `complete-react-step-preserves-done` / `complete-react-step-preserves-error-state` / `complete-react-step-preserves-step-counter` — Result recording preserves control bookkeeping

### Context Management Theorems (context-manager.lisp)

| Theorem | Statement | Significance |
|---------|-----------|---------------|
| `truncate-preserves-system-prompt` | System message always preserved after truncation | LLM always gets instructions |
| `truncate-to-fit-length-bound` | Truncated ≤ original length | Truncation reduces, never grows |
| `truncate-to-fit-fits` | Truncation fits the budget when the system prompt fits | Bounded context |
| `truncate-output-length-bound` | Tool output truncation ≤ `max-chars` | Bounded tool results |
| `trim-conversation-to-fit-fits` | Retained system + messages fit | Correct budget handling |
| `chat-message-list-p-of-append` | Append preserves message list type | Type safety for message building |

---

## Historical: Encapsulated Tool Design (Not Implemented)

Earlier versions described external tools with an ACL2 `external-tool-call`
encapsulation and bounded-response axioms. That function had no runtime
callers and has been removed. The current agent uses the HTTP MCP adapter
described under Supported Runtime Path; its external responses are not
axiomatized or formally bounded by ACL2.

### Planned MCP Tools

| Tool | Type | Purpose | MCP Endpoint |
|------|------|---------|--------------|
| Oxigraph | RDF/OWL KG | Structured knowledge queries | `:kg-oxigraph` |
| Horned-OWL | OWL Reasoner | Ontology reasoning | (via Oxigraph) |
| Qdrant | Vector Store | Similarity search, schema mapping | `:vector-qdrant` |
| LLM | Language Model | Reasoning, generation | `:llm` |

---

## LLM Integration (Phase 1.5)

### Overview

HTTP client integration for LM Studio using the Kestrel `htclient` library (wraps dexador). FTY-typed message structures enable verified reasoning about conversation flow while JSON serialization handles the wire protocol.

### Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    Verified Agent (ACL2)                        │
│  verified-agent.lisp                                            │
│  └── Defines pure state transitions and authorization checks    │
├─────────────────────────────────────────────────────────────────┤
│                    LLM Client (ACL2)                            │
│  llm-client.lisp                                                │
│  ├── llm-chat-completion (model, messages, state) → response    │
│  ├── Uses FTY chat-message types for verified reasoning         │
│  └── Includes kestrel/htclient for HTTP POST                    │
├─────────────────────────────────────────────────────────────────┤
│                    LLM Types (ACL2)                             │
│  llm-types.lisp                                                 │
│  ├── chat-role (deftagsum: :system, :user, :assistant, :tool)   │
│  ├── chat-message (defprod: role, content)                      │
│  └── chat-message-list (deflist)                                │
├─────────────────────────────────────────────────────────────────┤
│                    Raw Lisp Bridge                              │
│  llm-client-raw.lsp                                             │
│  ├── serialize-chat-message → JSON object                       │
│  ├── serialize-messages → JSON array                            │
│  └── serialize-chat-request → full OpenAI-format body           │
└─────────────────────────────────────────────────────────────────┘
                              │
                              │ HTTP POST (JSON)
                              ▼
┌─────────────────────────────────────────────────────────────────┐
│  LM Studio (host.docker.internal:1234)                          │
│  OpenAI-compatible /v1/chat/completions endpoint                │
└─────────────────────────────────────────────────────────────────┘
```

### LLM Type Definitions

#### chat-role (deftagsum)

| Variant | Purpose |
|---------|---------|
| `:system` | System prompt / instructions |
| `:user` | User input |
| `:assistant` | Model response |
| `:tool` | Tool result (future: MCP integration) |

#### chat-message (defprod)

| Field | Type | Description |
|-------|------|-------------|
| `role` | `chat-role-p` | Message role |
| `content` | `stringp` | Message text |

*Future extension for MCP: add optional `tool-calls` and `tool-call-id` fields*

#### chat-message-list (deflist)

List of `chat-message` for conversation history.

### LLM Client API

```lisp
(define llm-chat-completion
  ((model stringp "Model identifier, e.g., 'local-model'")
   (messages chat-message-list-p "Conversation history")
   state)
  :returns (mv (error "NIL on success or error string")
               (response "Assistant response content" stringp)
               state))
```

### Configuration

| Parameter | Default | Description |
|-----------|---------|-------------|
| `*lm-studio-endpoint*` | `"http://host.docker.internal:1234/v1/chat/completions"` | LM Studio API URL |
| `*llm-connect-timeout*` | 30 | Connection timeout (seconds) |
| `*llm-read-timeout*` | 120 | Read timeout (seconds, higher for slow models) |

### Wire Protocol

**Request (OpenAI format):**
```json
{
  "model": "local-model",
  "messages": [
    {"role": "system", "content": "You are a helpful assistant."},
    {"role": "user", "content": "Hello!"}
  ]
}
```

**Response parsing:** Extract `choices[0].message.content` from JSON response.

### Error Handling

- HTTP 200-299: Success, parse JSON response
- HTTP 4xx/5xx: Return error string with status code
- Connection errors: Return error string with exception message
- JSON parse errors: Return error string with parse failure details

### File Structure

```
experiments/agents/
├── verified-agent.lisp      # Main agent (existing)
├── verified-agent.acl2      # Cert setup (existing)
├── llm-types.lisp           # FTY message types (new)
├── llm-client.lisp          # HTTP client wrapper (new)
├── llm-client-raw.lsp       # JSON serialization (new)
└── llm-client.acl2          # Cert setup with ttags (new)
```

---

## Context Management (Phase 1.6)

### Overview

Verified context length management following mini-swe-agent's pattern but with ACL2 formal verification. Ensures conversation history fits in model context windows with system prompt always preserved.

### Design Principles (from mini-swe-agent)

1. **Simple list-based storage** — Messages stored as `chat-message-list`
2. **Sliding window truncation** — Drop oldest non-system messages when context full
3. **System prompt preservation** — First message (system) always kept
4. **Output truncation** — Large tool outputs use head+tail strategy
5. **Conservative estimation** — 4 chars/token avoids context overflow

### Constants

| Constant | Value | Purpose |
|----------|-------|---------|
| `*chars-per-token*` | 4 | Conservative token estimation |
| `*context-safety-margin*` | 500 | Reserved tokens for response |
| `*output-head-chars*` | 5000 | Tool output head portion |
| `*output-tail-chars*` | 5000 | Tool output tail portion |
| `*output-max-chars*` | 10000 | Total output truncation limit |

### Core Functions

#### Token Estimation

```lisp
(define estimate-tokens ((chars natp))
  :returns (tokens natp)
  ;; Ceiling division: (chars + 3) / 4
  (nfix (truncate (+ chars 3) 4)))

(define messages-token-estimate ((msgs chat-message-list-p))
  :returns (tokens natp)
  (estimate-tokens (messages-char-length msgs)))
```

#### Context Fitting

```lisp
(define available-tokens ((max-tokens natp))
  :returns (available natp)
  (if (> (nfix max-tokens) *context-safety-margin*)
      (- (nfix max-tokens) *context-safety-margin*)
    0))

(define messages-fit-p ((msgs chat-message-list-p) (max-tokens natp))
  :returns (fits booleanp)
  (b* ((total-tokens (messages-token-estimate msgs))
       (available (available-tokens max-tokens)))
    (<= total-tokens available)))
```

#### Sliding Window Truncation

```lisp
;; trim-conversation-to-fit keeps the system message and drops oldest
;; non-system messages while checking the combined list against the budget.
(define trim-conversation-to-fit
  ((sys-msg (or (null sys-msg) (chat-message-p sys-msg)))
   (msgs chat-message-list-p)
   (max-tokens natp))
  :returns (truncated chat-message-list-p)
  :measure (len msgs)
  ...)

(define truncate-to-fit ((msgs chat-message-list-p) (max-tokens natp))
  :returns (truncated chat-message-list-p)
  (b* ((sys-msg (extract-system-message msgs))
       (rest-msgs (non-system-messages msgs)))
    (trim-conversation-to-fit sys-msg rest-msgs max-tokens)))
```

#### Output Truncation

```lisp
(defconst *output-elision-marker* "[...]")

(define truncate-output ((output stringp) (max-chars natp))
  :returns (truncated stringp)
  ;; Returns output unchanged when it fits; otherwise a bounded head + marker + tail.
  ...)
```

### Agent-Level Conversation Functions

```lisp
;; Initialize conversation with system prompt
(define init-agent-conversation ((system-prompt stringp) (st agent-state-p))
  :returns (new-st agent-state-p))

;; Add messages with auto-truncation
(define add-user-msg ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p))

(define add-assistant-msg ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p))

(define add-tool-result ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p))  ; auto-truncates output

;; ReAct step with conversation management
(define react-step-with-conversation
  ((action agent-action-p)
   (tool tool-spec-p)
   (assistant-msg stringp)    ; LLM response
   (tool-result stringp)      ; Tool output
   (st agent-state-p))
  :returns (new-st agent-state-p)
  :guard (not (must-respond-p st)))
```

### Key Theorems

```lisp
;; System prompt always preserved during truncation (and result is non-empty)
(defthm truncate-preserves-system-prompt
  (implies (and (chat-message-list-p msgs)
                (consp msgs)
                (first-is-system-p msgs))
           (and (consp (truncate-to-fit msgs max-tokens))
                (equal (car (truncate-to-fit msgs max-tokens))
                       (car msgs)))))

;; Truncation never increases message count
(defthm truncate-to-fit-length-bound
  (implies (chat-message-list-p msgs)
           (<= (len (truncate-to-fit msgs max-tokens))
               (len msgs))))

;; Truncation produces a context that fits when the system prompt fits
(defthm truncate-to-fit-fits
  (implies (and (chat-message-list-p msgs)
                (or (null (extract-system-message msgs))
                    (messages-fit-p (list (extract-system-message msgs))
                                    max-tokens)))
           (messages-fit-p (truncate-to-fit msgs max-tokens) max-tokens)))

;; Conversation changes don't affect agent control flow
(defthm add-assistant-msg-preserves-must-respond-p
  (equal (must-respond-p (add-assistant-msg content st))
         (must-respond-p st)))
```

---

## Historical: Code Execution Design (Phase 1.8)

This phase write-up predates the current `chat-lib` runtime. Its external-Python-
driver pseudocode and auto-routing of `defun`/`defthm` to separate MCP tools are
not the current implementation. The supported runtime extracts one code fence,
preflights the `acl2-evaluate` tool through `prepare-react-step`, and then calls
the HTTP MCP client. See [Supported Runtime Path](#supported-runtime-path).

### Overview

Code execution enables the verified agent to run ACL2 expressions provided by the LLM. We use **acl2-mcp as an external driver** rather than calling ACL2s interface books from within ACL2. This keeps the verified core simple and inspectable.

### Design Principles

1. **External driver, verified permissions** — acl2-mcp handles execution, ACL2 controls permission
2. **Keep verified core simple** — No complex parsing/execution code in certified books
3. **MCP is already needed** — We want MCP tool support anyway; this is a natural fit
4. **Useful error messages** — ACL2 provides clear guard violations, undefined symbols, syntax errors

### Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    Verified Agent (ACL2)                        │
│  verified-agent.lisp                                            │
│  ├── execute-allowed field controls permission                  │
│  ├── tool-permitted-p checks execute permission                 │
│  └── can-invoke-tool-p gates tool invocation                    │
├─────────────────────────────────────────────────────────────────┤
│                    External Driver (Python/MCP Client)          │
│  ├── Extracts code from ```acl2 and ```lisp markdown blocks     │
│  ├── Checks agent state for execute permission                  │
│  ├── Calls acl2-mcp to evaluate code                            │
│  └── Formats result/error for LLM consumption                   │
├─────────────────────────────────────────────────────────────────┤
│                    acl2-mcp (MCP Server)                        │
│  ├── mcp_acl2-mcp_evaluate - Single expressions                 │
│  ├── mcp_acl2-mcp_admit - Test without saving                   │
│  ├── mcp_acl2-mcp_prove - Theorem proving                       │
│  └── Sessions for stateful development                          │
└─────────────────────────────────────────────────────────────────┘
```

### Why External Driver (not ACL2s books)?

The `acl2s-compute`, `acl2s-query`, and `acl2s-event` functions from `acl2s/interface/top` are designed for **Common Lisp programs calling into ACL2** (e.g., ACL2s IDE, raw Lisp mode). They are not meant to be called from certified ACL2 books.

Benefits of external driver approach:
- **Simpler verified core** — Easier to inspect and trust
- **Already have acl2-mcp** — No new code needed for execution
- **Better error messages** — acl2-mcp captures full ACL2 output
- **MCP ecosystem** — Same pattern for future tools (Oxigraph, Qdrant)

### acl2-mcp Error Messages (Tested)

| Input | Error Message |
|-------|---------------|
| `(+ 1 2)` | Returns `3` ✓ |
| `(+ 1 'bad)` | "The guard `(AND (ACL2-NUMBERP X) (ACL2-NUMBERP Y))` is violated by `(BINARY-+ 1 'BAD)`" |
| `(undefined-fn 1 2)` | "The symbol `UNDEFINED-FN` has neither a function nor macro definition in ACL2. Please define it." |
| `(car 5)` | "The guard `(OR (CONSP X) (EQUAL X NIL))` is violated by `(CAR 5)`" |
| `((nested (wrong)))` | "Function applications must begin with a symbol or LAMBDA expression" |
| `(let ((x 1) (y)) x)` | "The proper form of a let is `(let bindings dcl ... dcl body)` where bindings has the form `((v1 term) ...)`" |
| `(+ 1 2` | "end of file" (incomplete parens) |

These messages are clear enough for an LLM to learn from its mistakes.

### External Driver Implementation

The external driver (Python or orchestration layer) handles:

```python
# Pseudocode for external driver
def execute_acl2_code(agent_state, llm_response):
    # 1. Check permission in verified state
    if not agent_state.execute_allowed:
        return "Error: Code execution not permitted"
    
    # 2. Extract code blocks from markdown
    code_blocks = extract_code_blocks(llm_response)  # ```acl2 or ```lisp
    
    # 3. Execute via acl2-mcp
    results = []
    for code in code_blocks:
        result = mcp_acl2_evaluate(code)
        results.append(format_result(result))
    
    # 4. Return formatted results for LLM
    return "\n".join(results)

def extract_code_blocks(text):
    """Find ```acl2 and ```lisp fenced blocks"""
    # ... regex or simple parsing ...
    
def format_result(mcp_result):
    """Format for LLM consumption"""
    if "Error" in mcp_result:
        return f"Error: {extract_error_message(mcp_result)}"
    else:
        return f"Result: {extract_value(mcp_result)}"
```

### Current Tool Specification (`chat-lib.lisp`)

```lisp
(defconst *chat-tool-acl2-evaluate*
  (make-tool-spec
    :name 'acl2-evaluate
    :required-access 0        ; No file access needed
    :requires-execute t       ; Requires execute permission
    :token-cost 200           ; Fixed estimate per call
    :time-cost 10))           ; Fixed estimate per call
```

### Integration with Verified Agent

The agent's `execute-allowed` field gates code execution:

```lisp
;; In verified-agent.lisp - already proven
(define tool-permitted-p ((tool tool-spec-p) (st agent-state-p))
  :returns (result booleanp)
  (b* ((required-access (tool-spec->required-access tool))
       (requires-exec (tool-spec->requires-execute tool))
       (granted-access (agent-state->file-access st))
       (exec-allowed (agent-state->execute-allowed st)))
    (and (access-sufficient-p required-access granted-access)
         (or (not requires-exec) exec-allowed))))  ; <-- execute check

;; Theorem: can-invoke implies permitted (already proven)
(defthm permission-safety
  (implies (can-invoke-tool-p tool st)
           (tool-permitted-p tool st)))
```

### Testing Code Execution

For assistant-led ACL2 work, use the stdio MCP server directly with tool names
such as `evaluate`, `admit`, and `prove`. To exercise the ACL2-hosted runtime,
start the server's MCP 2.x HTTP listener separately with
`acl2-mcp --http-port 8000` and connect with `mcp-connect`; the stdio and HTTP
listeners are separate processes and do not share ACL2 sessions.

---

## MCP Client (ACL2 HTTP Client for acl2-mcp)

### Overview

The ACL2 runtime can call acl2-mcp over MCP 2.x Streamable HTTP. This is
optional for the devcontainer: VS Code itself launches acl2-mcp over stdio for
assistant use, while an ACL2-hosted agent needs a separate `acl2-mcp
--http-port 8000` process to expose an HTTP endpoint.

### Architecture

```
┌─────────────────────────────────────────────────────────────────┐
│                    ACL2 Chat Runtime                            │
│  chat-lib.lisp                                                  │
│  └── prepare-react-step → MCP call → complete-react-step        │
├─────────────────────────────────────────────────────────────────┤
│                    MCP Client (ACL2)                            │
│  mcp-client.lisp                                                │
│  ├── mcp-connect (endpoint, state) → (err, conn, state)         │
│  ├── mcp-call-tool (conn, tool, args, state) → (err, result)    │
│  └── mcp-acl2-execute (conn, code, state) → (err, result)       │
├─────────────────────────────────────────────────────────────────┤
│                    HTTP Client (ACL2)                           │
│  http-json.lisp (wraps dexador via quicklisp)                   │
│  ├── post-json-with-headers - HTTP POST returning headers       │
│  └── Uses :ttag :http-json for raw Lisp HTTP                    │
├─────────────────────────────────────────────────────────────────┤
│                    acl2-mcp (--http-port 8000)                  │
│  ├── Serves MCP 2.x Streamable HTTP at /mcp                     │
│  ├── Stateless 2026-07-28 per-request protocol                  │
│  └── ACL2 sessions created by the start_session tool            │
└─────────────────────────────────────────────────────────────────┘
```

### MCP 2.x Stateless HTTP Request Protocol

The `2026-07-28` protocol is stateless per request:

1. **No initialize handshake**: do not send `initialize` or wait for a transport session.
2. **Request envelope**: every POST includes `params._meta` with
   `io.modelcontextprotocol/protocolVersion` (`"2026-07-28"`) and
   `io.modelcontextprotocol/clientCapabilities` (`{}`), and may include
   `io.modelcontextprotocol/clientInfo`.
3. **Headers**: send `Content-Type: application/json`,
   `Accept: application/json, text/event-stream`,
   `mcp-protocol-version: 2026-07-28`, and `mcp-method: tools/call`.
   For tool calls, also send `mcp-name: <tool-name>`.
4. **Tool calls**: POST `{"method": "tools/call", "params": {"name": "evaluate", "arguments": {...}}}` to `/mcp`.
5. **ACL2 session**: `mcp-connect` calls the `start_session` tool and stores
   the returned ACL2 session ID in the connection; tool calls pass it as the
   `session_id` argument. This is unrelated to the removed HTTP transport
   session header.

### Key Files

| File | Purpose |
|------|---------|
| `http-json.lisp` | HTTP POST with JSON, returns response headers |
| `http-json-raw.lsp` | Raw Lisp dexador wrapper |
| `mcp-client.lisp` | MCP 2.x JSON-RPC client, stateless HTTP requests, ACL2 session management |
| `mcp-client-raw.lsp` | JSON serialization for MCP protocol |

### Critical Implementation Notes

**1. `include-raw` must come BEFORE functions that call raw Lisp stubs.**

When ACL2 compiles a guard-verified function, it bakes in the calls to other functions. If `include-raw` comes after a function definition, that function will use the **logical stub** (which typically returns nil/error) instead of the raw Lisp implementation.

```lisp
;; WRONG ORDER - mcp-connect will use logical stubs
(defun serialize-mcp-tool-call (tool-name args-json request-id protocol-version)
  (prog2$ (er hard? ...) "{}"))  ; Stub
(defun mcp-connect (endpoint state) ...)  ; Compiled with stub
(include-raw "mcp-client-raw.lsp")  ; Too late!

;; CORRECT ORDER - mcp-connect uses raw implementations  
(defun serialize-mcp-tool-call (tool-name args-json request-id protocol-version)
  (prog2$ (er hard? ...) "{}"))  ; Stub
(include-raw "mcp-client-raw.lsp")  ; Replaces stub
(defun mcp-connect (endpoint state) ...)  ; Compiled with raw
```

**2. SBCL inlines small functions - must use `(declaim (notinline ...))`**

Even with correct ordering, SBCL may inline tiny stub functions (e.g., ones that just return nil). This causes the compiled function to have the stub code embedded directly, bypassing the symbol-function lookup.

**Solution:** In the raw Lisp file, add `declaim` BEFORE the function definitions:

```lisp
;; In mcp-client-raw.lsp (at the top)
(declaim (notinline serialize-mcp-tool-call))
(declaim (notinline serialize-string-args))
(declaim (notinline parse-mcp-response-raw))
;; ... then define the actual implementations
```

This ensures SBCL always does a runtime function lookup rather than inlining.

### Testing Strategy

**Certification vs Integration Tests are completely separate:**

| Aspect | Certification | Integration Tests |
|--------|---------------|-------------------|
| When | `cert.pl mcp-client.lisp` | Separate script, manual REPL |
| What | Type correctness, guard verification, theorems | Actual HTTP calls to acl2-mcp |
| I/O | None (compile-time only) | Yes (runtime HTTP) |
| MCP server | Not required | Must be running |

**Certification** proves:
- Return types are correct (`mcp-connection-p`, `stringp`, etc.)
- Guards are verified (inputs satisfy preconditions)
- Raw Lisp stubs have correct signatures

**Integration tests** verify:
- HTTP requests actually work
- MCP session protocol is correct
- JSON serialization/parsing works
- Tool calls return expected results

### Integration Test Files

**`test_acl2_mcp_client.py`** — Tests the ACL2 mcp-client.lisp code:

```python
# Run with: python test_acl2_mcp_client.py
# Requires: acl2-mcp --http-port 8000, mcp-client.lisp certified

def test_mcp_connect():
    """ACL2 mcp-connect establishes session"""
    
def test_mcp_evaluate():
    """ACL2 mcp-acl2-evaluate: (+ 1 2 3) → 6"""
    
def test_mcp_admit():
    """ACL2 mcp-acl2-admit: defun without saving"""
    
def test_mcp_prove():
    """ACL2 mcp-acl2-prove: simple theorem"""
```

Each test:
1. Starts an ACL2 subprocess
2. Loads mcp-client book
3. Executes MCP client functions
4. Checks output for success patterns

### Running Integration Tests

```bash
# Terminal 1: Start the MCP 2.x HTTP server
acl2-mcp --http-port 8000

# Terminal 2: Run integration tests
python test_acl2_mcp_client.py

# Or test from ACL2 REPL (manual)
(include-book "mcp-client")
(mv-let (err conn state)
  (mcp-connect "http://localhost:8000/mcp" state)
  (if err (cw "Error: ~s0~%" err)
    (b* (((mv e r state) (mcp-acl2-evaluate conn "(+ 1 2)" state)))
      (cw "Result: ~s0~%" r))))
```

---

## Historical Roadmap: MCP Integration (Phase 1.9)

This roadmap proposed Oxigraph and Qdrant integrations; those tools are not
implemented here. The current optional ACL2-MCP HTTP client (with MCP request
IDs, initialized notification, and session cleanup) is documented above.

---

## Runtime Architecture (Future)

```
┌─────────────────────────────────────────────────────────────────┐
│                     Python Runtime (optional)                   │
├─────────────────────────────────────────────────────────────────┤
│  LangGraph Orchestration                                        │
│  ├── State management (mirrors ACL2 agent-state)                │
│  ├── Tool dispatch (future orchestration layer)                  │
│  └── Constraint enforcement (Z3 from extracted constraints)     │
├─────────────────────────────────────────────────────────────────┤
│  MCP Tool Clients                                               │
│  ├── oxigraph-mcp (SPARQL queries)                              │
│  ├── qdrant-mcp (vector search)                                 │
│  └── llm-mcp (chat completions)                                 │
└─────────────────────────────────────────────────────────────────┘

Note: With htclient integration, the agent can run entirely in ACL2/SBCL
without Python. Python runtime becomes optional for orchestration.
```

### Constraint Extraction

The decision functions can be extracted to Z3/Python for runtime enforcement:

```python
# Generated from ACL2 can-invoke-tool-p
def can_invoke_tool(tool: ToolSpec, state: AgentState) -> bool:
    permitted = (tool.required_access <= state.file_access and
                 (not tool.requires_execute or state.execute_allowed))
    budget_ok = (tool.token_cost <= state.token_budget and
                 tool.time_cost <= state.time_budget)
    return permitted and budget_ok
```

---

## Future Development

### Phase 2: Goal and Fact Management

Add structured knowledge tracking:

```lisp
(fty::defprod fact
  ((content stringp)
   (source symbolp)      ; :user, :kg, :llm, :inference
   (confidence natp)))   ; 0-100

(fty::deflist fact-list :elt-type fact)

;; Extend agent-state
(fty::defprod agent-state-v2
  ;; ... existing fields ...
  (facts fact-list-p :default nil)
  (goals goal-list-p :default nil))
```

**New theorems to prove:**
- `facts-monotonic` — Facts only grow (never deleted)
- `goal-progress` — Either goal achieved or step taken toward it

### Phase 3: Action History and Audit Trail

```lisp
(fty::defprod action-record
  ((action agent-action-p)
   (step natp)
   (success booleanp)
   (observation stringp)))

(fty::deflist action-history :elt-type action-record)
```

**Properties:**
- Complete audit trail of all decisions
- Enables replay and debugging
- Supports learning from execution

### Phase 4: Multi-Tool Orchestration

```lisp
(fty::defalist tool-registry
  :key-type symbolp
  :val-type tool-spec-p)

(define select-tool ((goal stringp) (registry tool-registry-p) (st agent-state-p))
  :returns (tool tool-spec-p)
  ;; Select best permitted tool for goal
  ...)
```

**Properties:**
- Tool selection respects permissions
- Fallback strategies when preferred tool unavailable

### Phase 5: Learning and Adaptation

- Track tool effectiveness per goal type
- Adjust cost estimates based on observations
- Prove that adaptations preserve safety properties

---

## Testing Strategy

### ACL2 Level

1. **Certification** — `cert.pl verified-agent.lisp` or `make experiments/agents/verified-agent.cert`
2. **Interactive testing** — ACL2 MCP server for REPL-driven exploration
3. **Theorem coverage** — Ensure key properties have proofs

### Testing Chat with the Verified Agent

#### Option 1: ACL2-MCP Interactive Session

Start a persistent ACL2 session using ACL2-MCP tools:

```lisp
;; Start session and load the verified agent
(include-book "/workspaces/acl2-swf-experiments/experiments/agents/verified-agent")

;; Create initial agent state
(defconst *test-state*
  (make-agent-state 
    :max-steps 10
    :token-budget 5000
    :time-budget 300
    :file-access 1      ; read access
    :execute-allowed nil
    :max-context-tokens 4000))

;; Initialize conversation
(defconst *state-with-conv*
  (init-agent-conversation 
    "You are a helpful assistant that follows user instructions."
    *test-state*))

;; Check messages
(get-messages *state-with-conv*)
;; => (((:SYSTEM) "You are a helpful assistant..."))

;; Add user message
(defconst *state-with-user*
  (add-user-msg "Hello, what can you help me with?" *state-with-conv*))

;; Simulate assistant response
(defconst *state-with-response*
  (add-assistant-msg "I can help with code analysis and questions!" *state-with-user*))

;; Check conversation preserved must-respond-p
(must-respond-p *state-with-response*)  ; => NIL (can continue)
(should-continue-p *state-with-response*)  ; => T (should continue)

;; Test context truncation
(messages-fit-p (get-messages *state-with-response*) 4000)  ; => T
```

#### Option 2: Full LLM Integration Test

Test with actual LLM (requires LM Studio running on host):

```lisp
;; Load LLM client
(include-book "/workspaces/acl2-swf-experiments/experiments/agents/llm-client")

;; Get available models
(mv-let (err models state)
  (llm-list-models state)
  (mv (if err
          (cw "Error: ~s0~%" err)
        (cw "Models: ~x0~%" models))
      state))

;; Create conversation using FTY constructors
(defconst *messages*
  (list (chat-message (chat-role-system) "You are a helpful assistant.")
        (chat-message (chat-role-user) "What is 2+2?")))

;; Call LLM (requires LM Studio at host.docker.internal:1234)
(mv-let (err response state)
  (llm-chat-completion "google/gemma-3-4b" *messages* state)
  (mv (if err
          (cw "Error: ~s0~%" err)
        (cw "Response: ~s0~%" response))
      state))
```

#### Option 3: Python Test Harness

Create a Python wrapper for end-to-end testing:

```python
# test_verified_agent.py
import subprocess
import json

def test_context_truncation():
    """Test that context management preserves system prompt."""
    # Create long conversation that needs truncation
    messages = [{"role": "system", "content": "System prompt"}]
    for i in range(100):
        messages.append({"role": "user", "content": f"Message {i}" * 100})
        messages.append({"role": "assistant", "content": f"Response {i}" * 100})
    
    # Verify in ACL2 session that truncation preserves system
    # (Implementation: shell out to acl2 or use ACL2-MCP)
    pass

def test_conversation_flow():
    """Test full ReAct conversation flow."""
    pass
```

### Runtime Level

1. **Property-based testing** — Generate random states, verify invariants
2. **Integration tests** — End-to-end with mock MCP tools
3. **Constraint validation** — Compare ACL2 decisions with Z3 decisions

---

## File Structure

```
experiments/agents/
├── verified-agent.lisp      # Main agent implementation (v1.4)
├── verified-agent.acl2      # Certification setup
├── verified-agent.cert      # Generated certificate
├── context-manager.lisp     # Context length management (v1.3)
├── context-manager.cert     # Generated certificate
├── llm-types.lisp           # FTY message types (v1.1)
├── llm-types.cert            
├── llm-client.lisp          # HTTP client wrapper (v1.1)
├── llm-client-raw.lsp       # JSON serialization (v1.1)
├── llm-client.acl2          # Cert setup with ttags (v1.1)
├── http-json.lisp           # HTTP POST utilities
├── Verified_Agent_Spec.md   # This specification
└── (future)
    ├── verified-agent-v2.lisp   # With facts/goals
    ├── mcp-client.lisp          # MCP JSON-RPC client
    └── z3_constraints.py        # Extracted constraints

acl2-mcp/                    # External driver for code execution
├── acl2_mcp/
│   ├── server.py            # MCP server implementation
│   └── ...
└── README.md
```

**Note:** `code-exec.lisp`, `code-exec.acl2`, `code-exec-demo.lisp` have been removed. Code execution is now handled by acl2-mcp as an external driver.

---

## ACL2 Development Patterns

### Guard Verification Strategies

When functions return typed values that callers need to use, ACL2's guard verification can be tricky because it expands function definitions rather than using theorems. Key patterns:

#### 1. Use Type-Prescription Rules

Return-type theorems need `:rule-classes :type-prescription` to be used during guard verification:

```lisp
(defthm natp-of-post-json-status
  (natp (mv-nth 2 (post-json url json-body headers ct rt state)))
  :rule-classes (:rewrite :type-prescription))
```

#### 2. Disable Definitions in Guard Hints

When calling functions with proven return types, disable the definition so ACL2 uses the type-prescription rules instead of expanding:

```lisp
(defun caller (state)
  (declare (xargs :guard-hints (("Goal" :in-theory (disable callee)))))
  (let ((result (callee state)))
    ;; ACL2 now uses natp-of-callee instead of expanding callee
    (process result)))
```

#### 3. Include Standard Library Lemmas

The `std/strings/explode-nonnegative-integer` book provides `character-listp-of-explode-nonnegative-integer`, essential when converting numbers to strings for error messages:

```lisp
(include-book "std/strings/explode-nonnegative-integer" :dir :system)
;; Now (coerce (explode-nonnegative-integer n 10 nil) 'string) verifies guards
```

#### 4. Oracle Pattern for External I/O

For network/file I/O that can't be verified, use `read-acl2-oracle` with proper coercion:

```lisp
(defun external-call (state)
  (mv-let (err val state)
    (read-acl2-oracle state)
    ;; Coerce to expected type for guard satisfaction
    (mv (if (stringp val) val nil)
        (if (natp val) val 0)  ; or (nfix val)
        state)))
```

### Incremental Development with ACL2-MCP

**Always test smaller pieces before integration:**

1. **Test return types** — Define minimal function, prove return-type theorem
2. **Test guard verification** — Write minimal caller, see if guards verify
3. **Identify missing lemmas** — Check which subgoals fail, search books for lemmas
4. **Iterate** — Fix one issue at a time, re-test

Example session pattern:
```lisp
;; In ACL2-MCP session
(defun test-fn (state) ...)
(defthm natp-of-test-fn (natp (mv-nth 1 (test-fn state))) :rule-classes :type-prescription)

;; Test caller
(defun test-caller (state)
  (declare (xargs :guard-hints (("Goal" :in-theory (disable test-fn)))))
  (let ((x (mv-nth 1 (test-fn state))))
    (explode-nonnegative-integer x 10 nil)))  ; Does this verify?
```

### Raw Lisp Bridge Pattern

For functionality requiring Common Lisp features (HTTP, JSON parsing):

```
foo.lisp          -- ACL2 logical definitions with guards
foo-raw.lsp       -- Raw Common Lisp implementations  
foo.acl2          -- Certificate config with :ttags
```

Key points:
- ACL2 definitions are stubs that call `(er hard? ...)`
- Raw definitions replace stubs via `(include-raw "foo-raw.lsp" :host-readtable t)`
- Guard theorems proven on logical definitions still hold
- Break deep nesting into helper functions for maintainability

### Searching the Books

When guard verification fails with "need to prove X about Y", search:

```bash
grep -r "X-of-Y\|Y.*X" /home/acl2/books/std --include="*.lisp" | head -20
```

Common locations:
- `std/strings/` — String and character operations
- `std/lists/` — List operations
- `arithmetic-5/` — Numeric properties
- `centaur/fty/` — FTY-related lemmas

### Learnings from Context Manager Implementation

#### 1. FTY Case Macros Require Variables

FTY-generated case macros (`chat-role-case`, `error-kind-case`, etc.) require a variable, not an expression:

```lisp
;; WRONG - causes macro expansion error
(chat-role-case (chat-message->role msg)
  :system ...)

;; CORRECT - bind to variable first
(let ((role (chat-message->role msg)))
  (chat-role-case role
    :system ...))
```

#### 2. ACL2 Binary Minus Only Takes 2 Arguments

```lisp
;; WRONG - ACL2's binary-* minus macro only takes 2 args
(- a b c)

;; CORRECT - nest the calls
(- (- a b) c)
```

#### 3. Explicit Fixes for FTY Return Types

When FTY functions are used in return positions, sometimes you need explicit fix wrappers:

```lisp
(define extract-system-message ((msgs chat-message-list-p))
  :returns (msg (or (chat-message-p msg) (not msg)))
  (b* ((msgs (chat-message-list-fix msgs)))
    (if (and (consp msgs)
             (let ((role (chat-message->role (car msgs))))
               (chat-role-case role :system t :otherwise nil)))
        (chat-message-fix (car msgs))  ; <- explicit fix for return type
      nil)))
```

#### 4. Prove Preservation Lemmas Before Guard Verification

When calling a function with a guard that checks conditions on input, and your input is the result of another function, prove that the intermediate function preserves those conditions:

```lisp
;; add-assistant-msg changes :messages but react-step needs (not (must-respond-p st))
;; Prove this first:
(defthm add-assistant-msg-preserves-must-respond-p
  (equal (must-respond-p (add-assistant-msg content st))
         (must-respond-p st)))

;; Now this function's guards verify:
(define react-step-with-conversation (... (st agent-state-p))
  :guard (not (must-respond-p st))
  (b* ((st (add-assistant-msg msg st))  ; preserves guard condition
       (st (react-step action tool st))) ; guard satisfied
    ...))
```

#### 5. Use `nfix` and `truncate` Instead of `ceiling`

ACL2's `ceiling` can cause proof difficulties with natural number bounds. Use `truncate` with adjustment:

```lisp
;; Conservative ceiling division: chars/4 rounded up
(define estimate-tokens ((chars natp))
  :returns (tokens natp)
  (nfix (truncate (+ chars 3) 4)))  ; (n+3)/4 = ceiling(n/4) for n≥0
```

---

## References

- [ACL2 FTY Documentation](https://www.cs.utexas.edu/users/moore/acl2/manuals/current/manual/?topic=FTY____FTY)
- [Oxigraph](https://github.com/oxigraph/oxigraph) — RDF graph database
- [Horned-OWL](https://github.com/phillord/horned-owl) — OWL library
- [Qdrant](https://github.com/qdrant/qdrant) — Vector similarity search
- [LangGraph](https://github.com/langchain-ai/langgraph) — Agent orchestration

---

## Historical Changelog

The entries below record earlier implementation claims and phases; they are
not a statement that the current end-to-end runtime is formally verified.

### v1.6 (2025-12-31)
- **Runtime Integration Complete (Phase 2.0)** — End-to-end working agent!
  - New `agent-runner.lisp` integrating verified-agent + llm-client + mcp-client
  - `run-code-agent` entry point for code execution agent
  - Text-based tool calling: `TOOL_CALL: tool-name | code`
  - Tool dispatch to ACL2 via MCP (evaluate, admit, prove)
  - Agent loop with proper termination (stops when no tool call)
- **MCP Client Fixed** — SBCL inlining bug resolved
  - Root cause: SBCL inlined stub functions returning NIL into compiled callers
  - Fix: `(declaim (notinline ...))` at top of mcp-client-raw.lsp
  - All 4 MCP client tests pass (connect, evaluate, admit, prove)
- Runtime state bundles agent-state + mcp-conn + model-id
- Successfully tested: factorial computation, theorem proving

### v1.5 (2025-12-31)
- **Code Execution via External Driver (Phase 1.8)** — Simplified architecture
  - acl2-mcp serves as external driver for code execution
  - Removed `code-exec.lisp`, `code-exec.acl2`, `code-exec-demo.lisp`
  - ACL2s interface books are for CL→ACL2 calls, not ACL2 books
  - Verified core remains simple: just permission checks
  - Error messages tested and confirmed useful for LLM learning
  - External driver handles: markdown extraction, acl2-mcp calls, result formatting
- **Key insight:** Keep verified ACL2 code simple and inspectable; push complexity to external drivers
- Updated copilot-instructions.md to reference this spec

### v1.4 (2025-12-31)
- **Code Execution (Phase 1.8)** — ACL2 code execution via `acl2s-compute`
  - Simplified implementation using ACL2s interface books directly
  - Deleted `code-exec-raw.lsp` (unnecessary custom wrappers)
  - Rewrote `code-exec.lisp` to use `acl2s-interface::acl2s-compute`
  - Extract code from both ` ```acl2` and ` ```lisp` markdown blocks
  - Error messages captured and returned to LLM for learning
  - Integrates with verified agent's `execute-allowed` permission
  - Tool specification: `*acl2-compute-tool*` with `:requires-execute t`
- **Key insight:** ACL2s books provide complete plumbing—no custom raw Lisp needed
- Updated MCP Integration to Phase 1.9 (after code execution)

### v1.3 (2025-12-30)
- **Context Management (Phase 1.6)** — Verified conversation history with context length management
  - New `context-manager.lisp` book with sliding window truncation
  - Token estimation (4 chars/token conservative)
  - System prompt always preserved (`truncate-preserves-system-prompt` theorem)
  - Output truncation following mini-swe-agent pattern (head+tail)
  - Extended `agent-state` with `messages`, `max-context-tokens`, `system-prompt`
  - New conversation functions: `init-agent-conversation`, `add-user-msg`, `add-assistant-msg`, `add-tool-result`
  - `react-step-with-conversation` for integrated ReAct + conversation management
  - Conversation preservation theorems (adding messages doesn't affect control flow)
- Updated architecture diagram with context management layer
- Added comprehensive testing instructions for chat interaction
- **Learnings documented:**
  - FTY case macros require variables, not expressions (use `let` binding)
  - ACL2's binary `-` only takes 2 args (nest for 3+)
  - Need explicit `chat-message-list-fix` wrappers for return types
  - Prove preservation lemmas before using functions in guards

### v1.2 (2025-12-30)
- Added ACL2 Development Patterns section
  - Guard verification strategies (type-prescription, disable hints)
  - Oracle pattern for external I/O
  - Incremental development with ACL2-MCP
  - Raw Lisp bridge pattern
  - Tips for searching the books
- Completed LLM HTTP integration implementation
  - http-json.lisp: Properly-guarded JSON POST
  - llm-client.lisp: LLM API wrapper (certified)
  - All guards verified, no bypassing

### v1.1 (2025-12-30)
- Added LLM HTTP integration plan (Phase 1.5)
- FTY types for chat messages (chat-role, chat-message, chat-message-list)
- HTTP client using Kestrel htclient library
- JSON serialization via raw Lisp bridge
- LM Studio endpoint configuration

### v1.0 (2025-12-30)
- Initial implementation with FTY types
- Core decision functions and state transitions
- Safety and termination theorems
- External tool oracle via encapsulate
- Successful certification

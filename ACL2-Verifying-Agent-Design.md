# ACL2 Verifying Agent — Design Notes

**Status:** Initial draft (December 18, 2026)

**Related:** [Purity and Side Effects in the ACL2 Core](ACL2-Purity-and-Side-Effects-Report.md)

## 1. Purpose and core thesis

This document describes an ACL2 **Verifying Agent**: an agent that generates and manages ACL2 code under a verification and effect policy.

The central principle is:

> **Generated code is presumed safe by default. Side effects and external observations are disabled unless they are explicitly enabled by the context in which the code is managed and run.**

The agent does not get to self-authorize effects. A generated declaration that it needs to write a file, run a command, or read an environment variable is only a capability request; the surrounding context grants or denies it. The default context granted to generated code is pure ACL2 with no host access, no trust tags, and no raw-Lisp execution.

### 1.1 Relationship to the "verified agent"

It is useful to distinguish two notions:

- **Verified agent:** an agent whose own decision logic is modeled and proven in ACL2 (for example, the ReAct decision core in `verified-agent.lisp` and `chat-lib.lisp`). Its proofs cover logical transitions; provider, HTTP, MCP, and OS effects remain trusted runtime behavior.
- **Verifying agent:** an agent that produces, checks, certifies, and runs generated ACL2 code on behalf of a user or manager. Its job is to preserve the safe-by-default property while managing generated code and its runtime context.

The two designs are complementary. A verifying agent can use a verified decision core for its own loop, but the generated code's safety comes from the verification and capability context, not from the agent's good intentions or from the LLM's output.

### 1.2 Two contexts

Keep the privileges of the **manager** and the **generated code** separate:

1. **Manager/management context:** the trusted environment in which the agent writes source files, invokes ACL2, requests certification, manages artifacts, and audits results. This context may have the capabilities needed to call ACL2 and the MCP server.
2. **Generated-code execution context:** the restricted context in which generated ACL2 code is translated, certified, evaluated, or run. By default it has no capabilities except pure computation and verification against an allowlisted base of books.

Generated code must not inherit ambient privileges from the manager, the ACL2 process, or the MCP server.

## 2. What ACL2 does and does not enforce

These constraints come from the ACL2 core audit; they shape the design and rule out relying on any single mechanism:

- **Logic mode is not operational purity.** Core logic-mode functions such as file I/O, environment access, and state-global mutation can perform real effects without a trust tag.
- **Certification is not an effect-freedom proof.** Certifying a book checks logical events and proofs; it does not run ordinary function bodies and does not establish that executable behavior is free of side effects. The `.cert` records logical events, proofs, and ttags, not an effect proof.
- **TTags are coarse and incomplete for this purpose.** `certify-book` defaults to `:ttags nil`, and `defttag` activates a trust tag, but many effectful primitives are not ttag-gated. Conversely, current workspace behavior should be checked: `acl2-mcp`'s `certify_book` tool defaults to `? t :ttags :all`; a safe verifying-agent profile must override that rather than inherit it.
- **Event-time protection is narrow.** `writes-okp` blocks `open-output-channel` during event processing to protect system state. It does not prevent effects in ordinary function evaluation, and `open-output-channel!` bypasses it when ttag-authorized.
- **Untouchables are symbol-level only.** [`push-untouchable`](https://www.cs.utexas.edu/users/moore/acl2/v8-7/combined-manual/index.html?topic=ACL2____PUSH-UNTOUCHABLE) can be placed in a `.acl2` portcullis file and blocks direct calls in later events. This is useful, but:
  - It is not universally applicable: badged functions (for example `len`, `car`, `setenv$`) cannot be made untouchable because of `apply$`.
  - Existing macros cannot be pushed directly; macro wrappers must be analyzed and handled separately.
  - It is symbol-level, not path-, argument-, or command-level.
  - It does not retroactively invalidate wrappers already admitted in included books, nor does it stop indirect calls or raw-Lisp behavior.
  - A portcullis push is replayed when the book is included, so the restriction can propagate into the importing session; `remove-untouchable` requires a ttag.
- **Guards are not effect checks.** Guards check logical/type/stobj preconditions, not file permissions or allowed commands.
- **`pure-raw-p` is only a whitelist helper.** It identifies raw-code functions currently known to be side-effect-free; absence from the whitelist means "not known pure", not "known impure."
- **A proof-event context can still execute code.** Macro expansion, `make-event`, `syntaxp` in metafunctions, clause processors, and evaluation events can run code during translation or certification. Generated code should be treated as untrusted input even when it is nominally only data for ACL2.

**Design consequence:** safe-by-default cannot be achieved by one ACL2 switch. It needs a context/policy layer, static classification, ACL2-level restrictions, and an OS/runtime sandbox.

## 3. The context model

A **verification context** (or **run context**) is the explicit authority attached to generated code. It is created by the host/policy engine, not by the generated code itself.

Conceptual fields:

```text
verification-context:
  context-id
  workspace-root
  trusted-books            ; allowlisted books/libraries
  capabilities             ; explicit grants; empty by default
    fs-read                ; paths/globs
    fs-write               ; paths/globs
    fs-delete              ; paths/globs
    env-read               ; variable names
    env-write              ; variable names
    process-exec           ; command allowlist
    network                ; endpoints/protocols
    terminal-output        ; allowed output destination
    mutable-global-state   ; ACL2 print/control/global settings
    time-and-randomness    ; observations/nondeterminism
    gc-and-caches          ; GC/hons/memoization controls
  ttag-allowlist           ; empty by default
  untouchable-fns          ; derived denied effect symbols plus policy extras
  untouchable-vars         ; state globals protected by policy
  resource-limits          ; time, memory, steps, output size
  sandbox-profile          ; container/OS permissions
  audit-sink               ; logs of grants, denials, and effects
```

### 3.1 Default context

The default context for generated code should be:

- **Pure ACL2 only:** no file reads or writes, no deletion, no environment reads or writes, no process execution, no network, no terminal output, no time/randomness, no GC/memoization mutations.
- **No trust tags:** `:ttags nil`; no `defttag`, no `progn!`, no raw mode, no `remove-untouchable-fn`, no `set-temp-touchable-*`.
- **No raw Lisp / host escape:** no raw-Lisp branches, no host reader evaluation, no arbitrary native code, no direct HTTP/MCP calls.
- **Allowlisted books only:** `include-book` must resolve to a trusted library set; arbitrary community books and portcullis files are not implicitly trusted just because they exist.
- **Certification policy:** no `skip-proofs`, no `defaxiom` (`:skip-proofs-okp nil`, `:defaxioms-okp nil`), no unapproved ttags, no generated metafunctions/clause processors/make-event hooks unless explicitly approved.
- **Scoped and attenuated:** capabilities granted to a sub-task or generated module should be subsets of the parent context. The default is "no effect"; enabling an effect requires a named grant for this context.

### 3.2 Capability categories

At minimum, distinguish these effect/observation categories:

| Capability | Examples of ACL2 primitives/surfaces | Default | ACL2-side fence | Runtime-side enforcement |
|---|---|---|---|---|
| File read | `open-input-channel`, `read-file-into-string`, `read-file-lines`, `read-file-bytes`, `read-file-characters`, `read-file-objects`, `read-object`, `file-length$` | Deny | Static classification; untouchable where possible | Read-only mount/ACL; path filtering |
| File write/create | `open-output-channel`, `fms`, `print-object$`, `write-objects-to-file`, `serialize-write`, `open-output-channel!` | Deny | Static + `push-untouchable` where possible; `writes-okp` for events; ttag nil | Writable path allowlist; restrictive mount |
| File delete | `delete-file$` | Deny | `push-untouchable` works for `delete-file$` | No write/delete access to protected paths |
| Environment read | `getenv$` | Deny | Static/classification; `getenv$` may be badged | Scrubbed environment; no secrets |
| Environment write | `setenv$` | Deny | Static; `setenv$` is badged so `push-untouchable` rejects it | Process isolation; environment controls |
| Process execution | `sys-call`, `sys-call+`, `sys-call*`, `break$`, `good-bye`, `sleep` | Deny | Ttags nil for `sys-call*`; static/classification | No shell/process capability; command allowlist if granted |
| Network / external calls | raw HTTP/MCP adapters, host bridges | Deny for generated code | Keep bridges in manager only; no raw Lisp | Network namespace / egress allowlist |
| Global session mutation | `put-global`, `f-put-global`, `set-cbd`, `set-print-*`, `set-guard-checking`, `reset-*`, `set-*` controls | Deny | Static/classification; selected vars on untouchable-vars | Fresh session/container per context |
| Terminal/stream output | `cw`, `cw!`, `fmt-to-comment-window`, `fms` to standard streams | Deny by default; optional logging sink | Static; `push-untouchable` where possible | Redirect output to audit log; size limits |
| Time/randomness/observation | `read-run-time`, `get-real-time`, `get-cpu-time`, `random$`, `read-idate` | Deny by default | Static; document nondeterminism | Isolated reproducible environment; mocked time if needed |
| GC/cache/memoization | `gc$`, `gc-verbose`, `hons-clear`, `hons-wash`, `clear-memoize-*`, `fast-alist-*`, `flush-compress` | Deny by default | Static; ttag nil for `!` variants | Dedicated process per run; resource limits |
| Proof/trust escape | `defttag`, `progn!`, `set-raw-mode-on`, `remove-untouchable`, `set-temp-touchable-*`, raw-Lisp forms | Deny | Ttags nil; static reject; policy-certification flags | Never expose raw Lisp/ttag-enabled ACL2 to generated code |

Notes:

- `std/io` readers are logic-mode and ttag-free, but they are still **external observations**. They belong under file-read capabilities, not in the pure default.
- OSLIB's executable file operations use `(defttag oslib)` in their executable books; granting them requires an explicit ttag and effect capability.
- Some functions cannot be protected by `push-untouchable` (badged functions, macros). Static analysis plus the runtime sandbox must cover the gap.
- `logical-story-of-io` and `io` describe ACL2's logical story for I/O; they explain why logic-mode I/O is admitted, not why it is safe to grant by default.

## 4. Verification and admission pipeline

A generated program should pass through a pipeline before any execution context runs it.

1. **Treat text as untrusted data.**
   - Parse generated ACL2 forms in a controlled reader/parser before ACL2 processes them.
   - Reject raw-Lisp escapes, host reader evaluation, and generated raw-Lisp files.
   - Do not evaluate generated forms simply to inspect them.

2. **Static effect classification.**
   - Walk top-level events, terms, macros, and macro expansions.
   - Classify each referenced symbol/macro against an effect table (read, write, delete, env, process, network, session mutation, nondeterminism, proof escape).
   - Flag generated `defmacro`, `make-event`, metafunctions, clause processors, custom rewrite/syntax hooks, and `value-triple` evaluation as executable-at-certification constructs requiring explicit approval.
   - Deny by default if classification is incomplete or the symbol is not in the approved pure/effect table.

3. **Build the portcullis from the context.**
   - Generate a `<book>.acl2` portcullis file containing explicit `(push-untouchable ...)` commands for denied direct-call function symbols that can be pushed.
   - Add `untouchable-vars` restrictions for denied state globals.
   - Do not let generated code supply its own portcullis or modify the policy; the manager constructs it.
   - Remember that portcullis commands are replayed when including the certified book; treat that as intended propagation and audit it.

4. **Certify under the policy.**
   - Use a fresh ACL2 process/image with no manager ttags.
   - Certify with `:ttags nil` (or the exact context allowlist), `:skip-proofs-okp nil`, `:defaxioms-okp nil`.
   - Allow only trusted books; verify include-book/portcullis inputs.
   - Do not evaluate generated code in the manager session that holds raw Lisp, network, or ttag privileges.

5. **Execute in a context-bound sandbox.**
   - Run generated functions only in a sandbox whose OS filesystem, environment, process, network, and resource permissions match the context.
   - Use explicit allowed-path mounts, scrubbed environment variables, disabled network by default, no host shell by default, output capture and limits.
   - Bind execution to a context ID and log all grants/denials/effects at the trusted boundary.

6. **Return structured feedback to the agent.**
   - Verification errors (proof failures, translation errors) and capability denials should be returned as machine-readable results.
   - A denial is not an implicit authorization to retry with a broader context. The agent may propose a capability request; the host/policy engine decides whether to create a new context and records the decision.

## 5. ACL2-side design details

### 5.1 Portcullis as an enforcement point

A tested pattern is:

```lisp
; <book>.acl2
(in-package "ACL2")

(push-untouchable delete-file$ t)
```

With `cert.pl`, these commands run before `certify-book` and become portcullis commands in the certificate. A book calling `delete-file$` then fails certification at translation:

```text
It is illegal to call DELETE-FILE$ because it has been placed on untouchable-fns.
```

Including the certified book replays the portcullis command, so the untouchable restriction propagates to the importing session. That is useful for enforcing a default-deny library boundary, but it is not a complete sandbox: it is symbol-level, cannot handle badged functions or macros, and cannot stop indirect calls or raw Lisp.

### 5.2 Proof and policy objects

The verification context should be modeled explicitly, ideally with ACL2 types so policy decisions can themselves be verified. Candidate properties for a future formal core:

- The default context grants no effect capability.
- A child context's capabilities are a subset of its parent's capabilities.
- A generated term accepted under a context cannot reference an effect symbol outside that context's grants (at least for the classification-covered fragment and direct calls).
- A capability denial cannot mutate the context or grant a capability.
- Manager-only operations (ttag creation, raw bridge access, policy creation) are unreachable from generated-code evaluation.

These are design targets rather than currently proven theorems. As with the verified agent, the proof boundary should be explicit: ACL2 can verify the logical policy/decision model; the raw bridge, OS sandbox, and runtime adapter remain trusted.

## 6. Workspace notes and implementation implications

- Existing `src/*.acl2` files are per-book portcullis files. Their commands are executed by `cert.pl` before certification. Add policy-derived `push-untouchable` commands there for the relevant books, or generate them per context.
- `src/chat-lib.acl2` currently carries `; cert-flags: ? t :ttags :all` for the chat runtime. That is a manager/runtime privilege, not a default for generated code. Generated code should use a separate context with `:ttags nil` or a minimal allowlist.
- `acl2-mcp/acl2_mcp/server.py` currently defaults `certify_book` to `? t :ttags :all`. A verifying-agent deployment should explicitly pass policy-derived flags and should not rely on the MCP default. Ideally the MCP layer should accept a context/policy object rather than ambient flags.
- Manager tools that need HTTP/MCP/raw Lisp should remain outside the generated-code context. Do not run generated ACL2 in a session that already has an active ttag or raw-Lisp state.
- The follow-up implementation should add:
  - A `verification-context` representation and policy decision function.
  - A pure/effect symbol classification table covering ACL2 core and approved library surfaces.
  - Generated portcullis + certification command builder.
  - Context-aware ACL2 evaluation/certification wrappers.
  - Sandbox and audit hooks at the process/MCP boundary.

## 7. Open questions

- How should capabilities be requested from the agent (structured manifest, explicit tool-call argument, or separate prompt)? How can we prevent the agent from treating a request as a grant?
- How complete can the ACL2-level static classifier be for macros, `make-event`, metafunctions, clause processors, and arbitrary community books?
- Which observations (file reads, time, randomness, GC statistics) should be allowed without a capability when they do not affect the proven result? The default should remain deny; exceptions need justification.
- How closely should the sandbox mirror ACL2's logical model for reads/writes (for example, mounted read-only libraries versus writable artifact directories)?
- How to handle books that are trusted libraries but themselves use ttags (such as OSLIB executable books): per-book allowlists, separate manager/worker processes, or separate sandbox images?
- Should the context policy be an ACL2 data structure with proofs, or an external policy engine with an ACL2-checkable certificate? A hybrid is likely most practical.
- What is the user-facing workflow for reviewing and approving capability grants, and what audit record must be retained for each generated code artifact and run?

## 8. Non-goals for the first draft

- Replacing ACL2's soundness or proof checking.
- Proving the correctness or safety of arbitrary OS/network sandboxes.
- Treating guards, logic-mode admission, or certification as an effect-freedom certificate.
- Allowing generated code to manage its own trust tags, portcullis, or evaluation environment.

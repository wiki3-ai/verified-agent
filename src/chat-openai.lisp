; Chat OpenAI - Interactive Demo with OpenAI Cloud Provider
; =========================================================
; This file demonstrates using OpenAI's API instead of a local LLM.
;
; Prerequisite:
;   Set OPENAI_API_KEY in the environment.
; For ACL2 code execution from this agent, also start the acl2-mcp HTTP server
; (acl2-mcp --http-port 8000) in a separate process; without it the chat can
; still run but MCP execution is disabled.
;
; Usage:
;   cd src
;   acl2
;   (ld "chat-openai.lisp")
;   (chat-openai state)

(in-package "ACL2")

;;;============================================================================
;;; Load common definitions
;;;============================================================================

(include-book "chat-lib"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador) 
          (:http-json) (:llm-client) (:mcp-client) (:chat-loop)))

;;;============================================================================
;;; OpenAI Configuration (uses OPENAI_API_KEY env var)
;;;============================================================================

(defconst *openai-model* "gpt-5-mini")

(defun openai-provider-config-from-env (state)
  "Build the OpenAI provider config from OPENAI_API_KEY at runtime.
   Returns (mv error config state)."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp api-key state)
    (getenv$ "OPENAI_API_KEY" state)
    (declare (ignore erp))
    (let ((key (if (stringp api-key) api-key "")))
      (mv (if (equal key "")
              "OPENAI_API_KEY is not set. Export it before calling chat-openai."
            nil)
          (make-openai-provider-config key *openai-model*)
          state))))

;;;============================================================================
;;; Main Entry Point
;;;============================================================================

(defun chat-openai (state)
  "Start an interactive chat session with OpenAI.
   Uses OPENAI_API_KEY environment variable for authentication."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp config state)
    (openai-provider-config-from-env state)
    (if erp
        (prog2$ (cw "~%OpenAI error: ~s0~%~%" erp)
                (mv *initial-chat-state* state))
      (interactive-chat-loop-with-provider *initial-chat-state* config state))))

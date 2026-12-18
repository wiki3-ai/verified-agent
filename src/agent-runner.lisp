; One-shot entry point for the verified chat runtime.

(in-package "ACL2")

(include-book "chat-lib"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador)
          (:http-json) (:llm-client) (:mcp-client) (:chat-loop)))

(fty::defprod runtime-state
  ((agent agent-state-p)
   (mcp-conn mcp-connection-p)
   (model-id stringp :default ""))
  :layout :list)

(defun run-code-agent (user-query model-id state)
  "Run one user turn through the verified provider loop and ACL2-MCP."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (mcp-err mcp-conn state)
    (mcp-connect *mcp-default-endpoint* state)
    (if mcp-err
        (mv mcp-err nil state)
      (mv-let (agent-st state)
        (chat-turn-with-provider
         user-query
         *initial-chat-state*
         (make-local-provider-config model-id)
         mcp-conn
         state)
        (mv nil
            (make-runtime-state
             :agent agent-st
             :mcp-conn mcp-conn
             :model-id model-id)
            state)))))

(defmacro test-code-agent (query model-id)
  `(make-event
    (mv-let (err runtime state)
      (run-code-agent ,query ,model-id state)
      (declare (ignore err runtime))
      (mv nil '(value-triple :agent-done) state))))
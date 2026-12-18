; Chat Demo - Fixed Query Demonstration
; =====================================
; This book defines a runnable demonstration of the ReAct agent.
; Loading it performs no network I/O.
;
; Usage (interactive):
;   cd src
;   acl2
;   (ld "chat-demo.lisp")
;   (chat-demo state)
;
; For interactive chat, see chat.lisp instead.

(in-package "ACL2")

;;;============================================================================
;;; Load common definitions
;;;============================================================================

(include-book "chat-lib"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador)
          (:http-json) (:llm-client) (:mcp-client) (:chat-loop)))

;;;============================================================================
;;; Demo State and Helper Functions
;;;============================================================================

(defconst *demo-agent-v0*
  (init-agent-conversation *default-system-prompt* *default-agent-config*))

(defconst *read-file-tool*
  (make-tool-spec
    :name 'read-file
    :required-access 1
    :requires-execute nil
    :token-cost 100
    :time-cost 5))

(defun demo-query (prompt model-id agent state)
  "Run one user/assistant exchange for the demo."
  (declare (xargs :mode :program :stobjs state))
  (let ((agent-with-user (add-user-msg prompt agent)))
    (prog2$ (show-conversation agent-with-user)
      (mv-let (err response state)
        (llm-chat-completion model-id (get-messages agent-with-user) state)
        (if err
            (prog2$ (cw "~%LLM Error: ~s0~%" err)
                    (mv agent-with-user state))
          (let ((agent-with-assistant
                 (add-assistant-msg response agent-with-user)))
            (prog2$ (cw "~%Assistant: ~s0~%" response)
              (prog2$ (show-conversation agent-with-assistant)
                      (mv agent-with-assistant state)))))))))

(defun run-chat-demo (state)
  "Run the fixed demo queries. Performs network I/O only when invoked."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (err models state)
    (llm-list-models-full state)
    (if err
        (prog2$ (cw "~%Error getting models: ~s0~%" err)
                (mv nil state))
      (prog2$
       (cw "~%Available models: ~x0~%" (len models))
       (prog2$
        (cw "Loaded completions models: ~x0~%"
            (len (filter-loaded-completions-models models)))
        (let ((selected (select-completions-model models *model-prefs*)))
          (if (not selected)
              (prog2$
               (cw "~%WARNING: No suitable model found! Make sure LM Studio is running.~%")
               (mv nil state))
            (let ((model-id (model-info->id selected)))
              (prog2$
               (cw "~%Selected model: ~s0 (context: ~x1 tokens)~%"
                   model-id
                   (model-info->loaded-context-length selected))
               (prog2$
                (cw "~%Agent initialized. Messages: ~x0~%"
                    (len (get-messages *demo-agent-v0*)))
                (mv-let (agent-v2 state)
                  (demo-query
                   "Hello! Can you explain what a formally verified agent is?"
                   model-id *demo-agent-v0* state)
                  (mv-let (agent-v4 state)
                    (demo-query
                     "What properties have been proven about this agent?"
                     model-id agent-v2 state)
                    (mv-let (agent-v6 state)
                      (demo-query
                       "That's impressive! How does the context management work?"
                       model-id agent-v4 state)
                      (prog2$
                       (show-context-usage agent-v6)
                       (let* ((agent-with-tool
                               (add-tool-result
                                "File contents of verified-agent.lisp (first 500 chars):
; Verified ReAct Agent - ACL2 Implementation
; This file implements a formally verified ReAct agent...
(in-package \"ACL2\")
(include-book \"std/util/define\" :dir :system)
..."
                                agent-v6)))
                         (prog2$
                          (show-conversation agent-with-tool)
                          (prog2$
                           (cw "~%Can invoke read-file tool: ~x0~%"
                               (can-invoke-tool-p *read-file-tool* agent-v6))
                           (let* ((after-react
                                   (if (and (not (must-respond-p agent-v6))
                                            (can-invoke-tool-p
                                             *read-file-tool* agent-v6))
                                       (react-step-with-conversation
                                        (agent-action-tool-call
                                         'read-file "verified-agent.lisp")
                                        *read-file-tool*
                                        "I'll read the verified-agent.lisp file to show you the implementation."
                                        "File read successfully. Contents: (in-package ACL2)..."
                                        agent-v6)
                                     agent-v6)))
                             (prog2$
                              (cw "~%After ReAct step:~%")
                              (prog2$
                               (cw "  Step counter: ~x0~%"
                                   (agent-state->step-counter after-react))
                               (prog2$
                                (cw "  Token budget: ~x0~%"
                                    (agent-state->token-budget after-react))
                                (prog2$
                                 (cw "  Message count: ~x0~%"
                                     (len (get-messages after-react)))
                                 (prog2$
                                  (cw "~%~%========================================~%")
                                  (prog2$
                                   (cw "Chat Demo Complete!~%")
                                   (prog2$
                                    (cw "========================================~%")
                                    (prog2$
                                     (cw "~%Key points demonstrated:~%")
                                     (prog2$
                                      (cw "  1. Agent state initialization~%")
                                      (prog2$
                                       (cw "  2. Conversation management (add-user-msg, add-assistant-msg)~%")
                                       (prog2$
                                        (cw "  3. Context length tracking~%")
                                        (prog2$
                                         (cw "  4. Tool result handling~%")
                                         (prog2$
                                          (cw "  5. ReAct step with conversation~%")
                                          (prog2$
                                           (cw "~%For interactive chat, use chat.lisp instead:~%")
                                           (prog2$
                                            (cw "  (ld \"chat.lisp\")~%")
                                            (prog2$
                                             (cw "  (chat-setup)~%")
                                             (prog2$
                                              (cw "  (chat \"your message\")~%")
                                              (mv after-react state))))))))))))))))))))))))))))))))))))

(defmacro chat-demo ()
  "Run the fixed demo queries when invoked."
  '(make-event
    (mv-let (agent state)
      (run-chat-demo state)
      (declare (ignore agent))
      (mv nil '(value-triple :chat-demo-complete) state))))

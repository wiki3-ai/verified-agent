; Chat Library - Common definitions for interactive chat
; =====================================================
; This file provides the core functions for running a ReAct agent
; with LLM and code execution support.
;
; Usage:
;   (include-book "chat-lib" :ttags ...)
;   Then use interactive-chat-loop or build your own chat flow.

(in-package "ACL2")

;;;============================================================================
;;; Dependencies
;;;============================================================================

(include-book "verified-agent")
(include-book "llm-client"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador) (:http-json) (:llm-client)))
(include-book "mcp-client"
              :ttags ((:quicklisp) (:quicklisp.dexador) (:http-json) (:mcp-client)))

;;;============================================================================
;;; Configuration Constants
;;;============================================================================

;; Model preferences in order - first match wins
(defconst *model-prefs* '("qwen" "nemotron" "llama" "gemma"))

;; Default system prompt for the ReAct agent
(defconst *default-system-prompt*
  "You are a helpful AI assistant running inside a formally verified ReAct agent framework built in ACL2.

You have access to ACL2 code execution. To run ACL2 code, put it in a fenced code block:

```acl2
(+ 1 2 3)
```

or:

```lisp
(defun factorial (n) (if (zp n) 1 (* n (factorial (1- n)))))
```

I will execute the code and show you the result. You can then continue reasoning or give a final answer.

Be concise. Show your reasoning.")

;; Default agent configuration
(defconst *default-agent-config*
  (make-agent-state 
    :max-steps 20              ; Allow up to 20 conversation turns
    :token-budget 50000        ; Token budget for LLM and tool calls
    :time-budget 3600          ; 1 hour time budget
    :file-access 1             ; Read access to files
    :execute-allowed t         ; Code execution enabled
    :max-context-tokens 8000   ; Context window size
    :satisfaction 0))          ; Starting satisfaction

;; ACL2 execution is authorized and charged through the verified transition.
(defconst *chat-tool-acl2-evaluate*
  (make-tool-spec
   :name 'acl2-evaluate
   :required-access *access-none*
   :requires-execute t
   :token-cost 200
   :time-cost 10))

;;;============================================================================
;;; Provider Configuration Helpers
;;;============================================================================

;; Create OpenAI provider config from environment variable or parameter
(defun make-openai-provider-config (api-key model)
  "Create OpenAI provider configuration.
   API-KEY: Your OpenAI API key
   MODEL: Model name (e.g., \"gpt-4o-mini\", \"gpt-4o\", \"gpt-4-turbo\")"
  (declare (xargs :guard (and (stringp api-key) (stringp model))))
  (make-llm-provider-config
   :provider (llm-provider-openai)
   :endpoint *openai-endpoint*
   :api-key api-key
   :model model
   :org-id ""))

;; Create local LM Studio provider config
(defun make-local-provider-config (model)
  "Create local LM Studio provider configuration.
   MODEL: Model identifier from LM Studio"
  (declare (xargs :guard (stringp model)))
  (make-llm-provider-config
   :provider (llm-provider-local)
   :endpoint *lm-studio-endpoint*
   :api-key ""
   :model model
   :org-id ""))

;; Create custom OpenAI-compatible provider config
(defun make-custom-provider-config (endpoint api-key model)
  "Create custom OpenAI-compatible provider configuration.
   ENDPOINT: API endpoint URL
   API-KEY: API key (empty string if not needed)
   MODEL: Model identifier"
  (declare (xargs :guard (and (stringp endpoint) 
                              (stringp api-key) 
                              (stringp model))))
  (make-llm-provider-config
   :provider (llm-provider-custom)
   :endpoint endpoint
   :api-key api-key
   :model model
   :org-id ""))

;; Unsloth Desktop runs on the host and exposes an OpenAI-compatible API.
;; The API key is never stored in this repo; chat-unsloth.lisp reads it from
;; the UNSLOTH_API_KEY environment variable.
(defconst *unsloth-endpoint*
  "http://host.docker.internal:8888/v1/chat/completions")

(defconst *unsloth-models-endpoint*
  "http://host.docker.internal:8888/v1/models")

;; Create Unsloth Desktop provider config
(defun make-unsloth-provider-config (api-key model)
  "Create Unsloth Desktop provider configuration.
   API-KEY: Unsloth API key (read from UNSLOTH_API_KEY)
   MODEL: Model identifier loaded in Unsloth Desktop"
  (declare (xargs :guard (and (stringp api-key) (stringp model))))
  (make-llm-provider-config
   :provider (llm-provider-custom)
   :endpoint *unsloth-endpoint*
   :api-key api-key
   :model model
   :org-id ""))

;;;============================================================================
;;; Display Helpers
;;;============================================================================

(defun show-messages (msgs)
  "Display a list of chat messages."
  (declare (xargs :mode :program))
  (if (endp msgs)
      nil
    (let* ((msg (car msgs))
           (role (chat-message->role msg))
           (content (chat-message->content msg))
           (role-str (chat-role-case role
                       :system "SYSTEM"
                       :user "USER"
                       :assistant "ASSISTANT"
                       :tool "TOOL")))
      (prog2$ (cw "~%[~s0]~%~s1~%" role-str content)
              (show-messages (cdr msgs))))))

(defun show-conversation (st)
  "Display the full conversation from an agent state."
  (declare (xargs :mode :program))
  (prog2$ (cw "~%========== Conversation ==========")
          (prog2$ (show-messages (get-messages st))
                  (cw "~%===================================~%"))))

(defun show-context-usage (st)
  "Display context token usage statistics."
  (declare (xargs :mode :program))
  (let* ((msgs (get-messages st))
         (char-len (messages-char-length msgs))
         (token-est (messages-token-estimate msgs))
         (max-tokens (agent-state->max-context-tokens st)))
    (prog2$ (cw "~%Context Usage:~%")
      (prog2$ (cw "  Total characters: ~x0~%" char-len)
        (prog2$ (cw "  Estimated tokens: ~x0~%" token-est)
          (prog2$ (cw "  Max tokens: ~x0~%" max-tokens)
            (cw "  Fits in context: ~x0~%" 
                (messages-fit-p msgs max-tokens))))))))

;;;============================================================================
;;; Code Execution Support
;;;============================================================================

;; Strip leading whitespace from character list
(defun strip-leading-ws (lst)
  (declare (xargs :mode :program))
  (if (endp lst) nil
    (if (member (car lst) '(#\Space #\Tab #\Newline #\Return))
        (strip-leading-ws (cdr lst))
      lst)))

;; Trim whitespace from string
(defun my-string-trim (str)
  (declare (xargs :mode :program))
  (let* ((chars (coerce str 'list))
         (trimmed (strip-leading-ws chars))
         (rev-trimmed (strip-leading-ws (reverse trimmed))))
    (coerce (reverse rev-trimmed) 'string)))

;; Extract first ```acl2 or ```lisp code block from text
(defun extract-code-block (response)
  "Extract the first ACL2/Lisp code block from a response string."
  (declare (xargs :mode :program))
  (let* ((acl2-start (search "```acl2" response))
         (lisp-start (search "```lisp" response))
         (start-marker (cond ((and acl2-start lisp-start)
                              (if (< acl2-start lisp-start) "```acl2" "```lisp"))
                             (acl2-start "```acl2")
                             (lisp-start "```lisp")
                             (t nil)))
         (start-pos (cond ((and acl2-start lisp-start)
                           (min acl2-start lisp-start))
                          (acl2-start acl2-start)
                          (lisp-start lisp-start)
                          (t nil))))
    (if (not start-pos)
        (mv nil "")
      (let* ((content-start (+ start-pos (length start-marker)))
             (newline-pos (search (coerce '(#\Newline) 'string)
                                  (subseq response content-start (length response))))
             (code-start (if newline-pos (+ content-start newline-pos 1) content-start))
             (rest (subseq response code-start (length response)))
             (end-pos (search "```" rest)))
        (if (not end-pos)
            (mv nil "")
          (mv t (my-string-trim (subseq rest 0 end-pos))))))))

;; Execute ACL2 code via MCP (simple version - just calls execute)
(defun execute-acl2-code-simple (code mcp-conn state)
  "Execute ACL2 code via MCP connection."
  (declare (xargs :mode :program :stobjs state))
  (if (not (mcp-connection-p mcp-conn))
      (mv "No MCP connection" "" state)
    (mcp-acl2-execute mcp-conn code state)))

;;;============================================================================
;;; ReAct Loop Implementation
;;;============================================================================

;; Record why a run stopped when the stopping condition is an exhausted resource
;; or step limit rather than an already-recorded error or a completed answer.
(defun finalize-loop-termination (agent-st max-steps)
  "Attach a resource or max-iteration error if the loop stopped for a limit."
  (declare (xargs :mode :program))
  (cond
   ((or (has-error-p agent-st)
        (agent-state->done agent-st))
    agent-st)
   ((>= (agent-state->satisfaction agent-st) *satisfaction-threshold*)
    (mark-done agent-st))
   ((or (= (agent-state->token-budget agent-st) 0)
        (= (agent-state->time-budget agent-st) 0))
    (set-error (error-kind-resource-exhausted) agent-st))
   ((or (>= (agent-state->step-counter agent-st)
            (agent-state->max-steps agent-st))
        (zp max-steps))
    (set-error (error-kind-max-iterations) agent-st))
   (t agent-st)))

(defun react-loop-with-provider (agent-st provider-config mcp-conn max-steps state)
  "Run one verified ReAct turn using a provider and optional ACL2-MCP connection."
  (declare (xargs :mode :program :stobjs state))
  (if (not (should-continue-p agent-st))
      (mv (finalize-loop-termination agent-st max-steps) state)
    (if (zp max-steps)
        (prog2$ (cw "~%[Max steps reached]~%")
                (mv (set-error (error-kind-max-iterations) agent-st) state))
      (mv-let (err response usage state)
      (llm-chat-completion-with-provider-and-usage provider-config (get-messages agent-st) state)
      (let ((agent-st (deduct-llm-token-cost
                       (if (natp usage)
                           usage
                         (if err 0
                           (+ (messages-token-estimate (get-messages agent-st))
                              (estimate-tokens (length response)))))
                       agent-st)))
      (if err
          (prog2$ (cw "~%LLM Error: ~s0~%" err)
                  (mv (set-error (error-kind-tool-error 'llm err) agent-st) state))
        (mv-let (found? code)
          (extract-code-block response)
          (let* ((action (if found?
                             (agent-action-tool-call 'acl2-evaluate code)
                           (agent-action-final-answer response)))
                 (prepared (if (must-respond-p agent-st)
                               (let ((recorded (increment-step
                                                (add-assistant-msg response agent-st))))
                                 (if found?
                                     (set-error (error-kind-resource-exhausted) recorded)
                                   (mark-done (update-satisfaction
                                               *satisfaction-threshold* recorded))))
                             (prepare-react-step
                              action *chat-tool-acl2-evaluate* response agent-st))))
            (prog2$ (cw "~%Assistant: ~s0~%" response)
              (cond
               ((has-error-p prepared)
                (prog2$ (cw "~%Tool call blocked by verified permission or budget checks.~%")
                        (mv prepared state)))
               ((not found?)
                (mv prepared state))
               (t
                (prog2$ (cw "~%[Executing: ~s0]~%" code)
                  (mv-let (exec-err result state)
                    (execute-acl2-code-simple code mcp-conn state)
                    (let* ((tool-result (if exec-err
                                            (concatenate 'string "Error: " exec-err)
                                          result))
                           (new-agent (complete-react-step action tool-result prepared))
                           (display-result (if (> (length tool-result) 300)
                                               (concatenate 'string
                                                            (subseq tool-result 0 300) "...")
                                             tool-result)))
                      (prog2$ (cw "~%Result: ~s0~%" display-result)
                        (react-loop-with-provider
                         new-agent provider-config mcp-conn (1- max-steps) state))))))))))))))))

(defun reset-agent-turn (agent-st)
  "Reset per-turn control state while preserving conversation and budgets."
  (change-agent-state agent-st
                      :step-counter 0
                      :done nil
                      :error-state (error-kind-none)))

(defun react-loop (agent-st model-id mcp-conn max-steps state)
  "Run the verified ReAct loop using the local OpenAI-compatible provider."
  (declare (xargs :mode :program :stobjs state))
  (react-loop-with-provider agent-st
                           (make-local-provider-config model-id)
                           mcp-conn max-steps state))

(defun chat-turn (user-msg agent-st model-id mcp-conn state)
  "Execute one chat turn with ReAct: add user message, run ReAct loop"
  (declare (xargs :mode :program :stobjs state))
  (let* ((turn-state (reset-agent-turn agent-st))
         (st-with-user (add-user-msg user-msg turn-state)))
    (react-loop st-with-user model-id mcp-conn
                (agent-state->max-steps st-with-user) state)))

;; Provider-aware chat turn
(defun chat-turn-with-provider (user-msg agent-st provider-config mcp-conn state)
  "Execute one chat turn with provider config: add user message, run ReAct loop"
  (declare (xargs :mode :program :stobjs state))
  (let* ((turn-state (reset-agent-turn agent-st))
         (st-with-user (add-user-msg user-msg turn-state)))
    (react-loop-with-provider st-with-user provider-config mcp-conn
                              (agent-state->max-steps st-with-user) state)))

;;;============================================================================
;;;============================================================================
;;; Input Reading
;;;============================================================================

(defun read-line-chars (acc state)
  "Accumulate characters until newline or EOF."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (char state)
    (read-char$ *standard-ci* state)
    (cond ((null char)  ; EOF
           (mv (if (null acc) nil (coerce (reverse acc) 'string)) state))
          ((eql char #\Newline)
           (mv (coerce (reverse acc) 'string) state))
          (t (read-line-chars (cons char acc) state)))))

(defun read-line-from-user (state)
  "Read a line from standard input, return (mv line state)."
  (declare (xargs :mode :program :stobjs state))
  (read-line-chars nil state))

;;;============================================================================
;;; Interactive Chat Loop
;;;============================================================================

(defun close-mcp-connection-if-present (mcp-conn state)
  "End the MCP ACL2 session when an active connection is supplied."
  (declare (xargs :mode :program :stobjs state))
  (if (and (mcp-connection-p mcp-conn)
           (mcp-connection-valid-p mcp-conn)
           (mcp-connection-has-acl2-session-p mcp-conn))
      (mcp-disconnect mcp-conn state)
    (mv nil "No ACL2 session to end" state)))

(defun interactive-chat-loop-aux (agent-st model-id mcp-conn state)
  "Helper for interactive chat loop with code execution."
  (declare (xargs :mode :program :stobjs state))
  (prog2$ (cw "~%You: ")
    (mv-let (input state)
      (read-line-from-user state)
      (if (or (null input)
              (equal input "/exit")
              (equal input "/quit"))
          (mv-let (disc-err disc-result state)
            (close-mcp-connection-if-present mcp-conn state)
            (declare (ignore disc-err disc-result))
            (prog2$ (cw "~%Goodbye!~%")
                    (mv agent-st state)))
        (mv-let (new-agent state)
          (chat-turn input agent-st model-id mcp-conn state)
          (interactive-chat-loop-aux new-agent model-id mcp-conn state))))))

;; Provider-aware interactive chat loop helper
(defun interactive-chat-loop-with-provider-aux (agent-st provider-config mcp-conn state)
  "Helper for interactive chat loop with provider config and code execution."
  (declare (xargs :mode :program :stobjs state))
  (prog2$ (cw "~%You: ")
    (mv-let (input state)
      (read-line-from-user state)
      (if (or (null input)
              (equal input "/exit")
              (equal input "/quit"))
          (mv-let (disc-err disc-result state)
            (close-mcp-connection-if-present mcp-conn state)
            (declare (ignore disc-err disc-result))
            (prog2$ (cw "~%Goodbye!~%")
                    (mv agent-st state)))
        (mv-let (new-agent state)
          (chat-turn-with-provider input agent-st provider-config mcp-conn state)
          (interactive-chat-loop-with-provider-aux new-agent provider-config mcp-conn state))))))

(defun interactive-chat-loop (agent-st model-id state)
  "Run an interactive ReAct chat loop with code execution. Type /exit to quit."
  (declare (xargs :mode :program :stobjs state))
  (prog2$ (cw "~%========================================~%")
    (prog2$ (cw "Interactive ReAct Chat with Code Execution~%")
      (prog2$ (cw "(type /exit to quit)~%")
        (prog2$ (cw "========================================~%")
          (prog2$ (cw "~%Connecting to MCP server...~%")
            (mv-let (mcp-err mcp-conn state)
              (mcp-connect *mcp-default-endpoint* state)
              (if mcp-err
                  (prog2$ (cw "MCP connection failed: ~s0~%" mcp-err)
                    (prog2$ (cw "Code execution disabled.~%")
                      (interactive-chat-loop-aux agent-st model-id nil state)))
                (prog2$ (cw "MCP connected.~%")
                  (prog2$ (if (mcp-connection-has-acl2-session-p mcp-conn)
                              (cw "ACL2 session: ~s0~%" 
                                  (mcp-connection->acl2-session-id mcp-conn))
                            (cw "Warning: No persistent ACL2 session (slower mode).~%"))
                    (interactive-chat-loop-aux agent-st model-id mcp-conn state)))))))))))

;; Provider-aware interactive chat loop
(defun interactive-chat-loop-with-provider (agent-st provider-config state)
  "Run an interactive ReAct chat loop with cloud/local provider. Type /exit to quit.
   
   Example usage with OpenAI:
     (interactive-chat-loop-with-provider 
       *initial-chat-state*
       (make-openai-provider-config \"sk-...\" \"gpt-4o-mini\")
       state)
   
   Example usage with local LM Studio:
     (interactive-chat-loop-with-provider 
       *initial-chat-state*
       (make-local-provider-config \"qwen2.5-coder-7b\")
       state)"
  (declare (xargs :mode :program :stobjs state))
  (let ((provider-name (llm-provider-to-string 
                        (llm-provider-config->provider provider-config)))
        (model-name (llm-provider-config->model provider-config)))
    (prog2$ (cw "~%========================================~%")
      (prog2$ (cw "Interactive ReAct Chat with ~s0~%" (string-upcase provider-name))
        (prog2$ (cw "Model: ~s0~%" model-name)
          (prog2$ (cw "(type /exit to quit)~%")
            (prog2$ (cw "========================================~%")
              (prog2$ (cw "~%Connecting to MCP server...~%")
                (mv-let (mcp-err mcp-conn state)
                  (mcp-connect *mcp-default-endpoint* state)
                  (if mcp-err
                      (prog2$ (cw "MCP connection failed: ~s0~%" mcp-err)
                        (prog2$ (cw "Code execution disabled.~%")
                          (interactive-chat-loop-with-provider-aux 
                           agent-st provider-config nil state)))
                    (prog2$ (cw "MCP connected.~%")
                      (prog2$ (if (mcp-connection-has-acl2-session-p mcp-conn)
                                  (cw "ACL2 session: ~s0~%" 
                                      (mcp-connection->acl2-session-id mcp-conn))
                                (cw "Warning: No persistent ACL2 session (slower mode).~%"))
                        (interactive-chat-loop-with-provider-aux 
                         agent-st provider-config mcp-conn state)))))))))))))

;;;============================================================================
;;; Session State Setup
;;;============================================================================

;; Initialize fresh agent state
(defconst *initial-chat-state*
  (init-agent-conversation *default-system-prompt* *default-agent-config*))

;;;============================================================================
;;; Interactive Chat Interface
;;; Discovery and MCP connection happen only when (chat-setup) is invoked;
;;; loading or certifying this book never performs network I/O.
;;;============================================================================

(defun chat-setup-fn (state)
  "Discover a local model and connect to the ACL2-MCP server at runtime.
   Returns an event form that installs *chat-model* and *chat-mcp*."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (err models state)
    (llm-list-models-full state)
    (declare (ignore err))
    (let* ((selected (select-completions-model models *model-prefs*))
           (model-id (if selected
                         (model-info->id selected)
                       "no-model-found")))
      (prog2$
       (if selected
           (cw "~%Selected model: ~s0 (context: ~x1 tokens)~%"
               model-id
               (model-info->loaded-context-length selected))
         (cw "~%WARNING: No model found. Ensure LM Studio is running.~%"))
       (mv-let (mcp-err mcp-conn state)
         (mcp-connect *mcp-default-endpoint* state)
         (prog2$
          (if mcp-err
              (cw "~%MCP connection failed: ~s0~%Code execution disabled.~%"
                  mcp-err)
            (prog2$
             (cw "~%MCP connected.~%")
             (if (mcp-connection-has-acl2-session-p mcp-conn)
                 (cw "ACL2 session: ~s0~%"
                     (mcp-connection->acl2-session-id mcp-conn))
               (cw "No persistent ACL2 session.~%"))))
          (mv nil
              `(progn
                 (redef+)
                 (defconst *chat-model* ,model-id)
                 (defconst *chat-mcp* ,(if mcp-err
                                           nil
                                         `',mcp-conn))
                 (redef-))
              state)))))))

(defmacro chat-setup ()
  "Discover a model and connect to ACL2-MCP for the interactive chat session."
  '(make-event (chat-setup-fn state)))

;; Initial values allow this book to certify without touching the network.
(defconst *chat-model* "")
(defconst *chat-mcp* nil)
(defconst *chat-agent* *initial-chat-state*)

(defun chat-fn (msg state)
  "Send a message and get a response. Updates *chat-agent* state."
  (declare (xargs :mode :program :stobjs state))
  (if (equal *chat-model* "")
      (prog2$
       (cw "~%No model selected. Run (chat-setup) first.~%")
       (mv nil '(value-triple :chat-setup-needed) state))
    (prog2$
     (cw "~%You: ~s0~%" msg)
     (mv-let (new-agent state)
       (chat-turn msg *chat-agent* *chat-model* *chat-mcp* state)
       (mv nil
           `(progn (redef+)
                   (defconst *chat-agent* ',new-agent)
                   (redef-))
           state)))))

(defmacro chat (msg)
  "Send a message to the chat agent. Example: (chat \"Hello!\")"
  `(make-event (chat-fn ,msg state)))

(defmacro chat-reset ()
  "Reset the conversation to initial state."
  '(progn
     (redef+)
     (defconst *chat-agent* *initial-chat-state*)
     (redef-)
     (value-triple :chat-reset)))

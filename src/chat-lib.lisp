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
; (depends-on "chat-loop-raw.lsp")

;;;============================================================================
;;; Configuration Constants
;;;============================================================================

;; Model preferences in order - first match wins
(defconst *model-prefs* '("qwen" "nemotron" "llama" "gemma"))

(defconst *default-chat-session-turn-limit* 100000)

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
  (if (endp lst) nil
    (if (member (car lst) '(#\Space #\Tab #\Newline #\Return))
        (strip-leading-ws (cdr lst))
      lst)))

;; Trim whitespace from string
(defun my-string-trim (str)
  (let* ((chars (coerce str 'list))
         (trimmed (strip-leading-ws chars))
         (rev-trimmed (strip-leading-ws (reverse trimmed))))
    (coerce (reverse rev-trimmed) 'string)))

;; Extract first ```acl2 or ```lisp code block from text
(defun extract-code-block (response)
  "Extract the first ACL2/Lisp code block from a response string."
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

(defun provider-response-for-loop (provider-config messages state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore provider-config messages))
  (mv-let (erp error-value state) (read-acl2-oracle state)
    (declare (ignore erp))
    (mv-let (erp response-value state) (read-acl2-oracle state)
      (declare (ignore erp))
      (mv-let (erp usage-value state) (read-acl2-oracle state)
        (declare (ignore erp))
        (mv (if (stringp error-value) error-value nil)
            (if (stringp response-value) response-value "")
            (if (natp usage-value) usage-value nil)
            state)))))

(defun execute-acl2-code-simple (code mcp-conn state)
  "Execute ACL2 code via MCP connection."
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore code mcp-conn))
  (mv-let (erp error-value state) (read-acl2-oracle state)
    (declare (ignore erp))
    (mv-let (erp result-value state) (read-acl2-oracle state)
      (declare (ignore erp))
      (mv (if (stringp error-value) error-value nil)
          (if (stringp result-value) result-value "")
          state))))

(defun read-user-input-for-loop (state)
  (declare (xargs :stobjs state :verify-guards nil))
  (mv-let (erp input state) (read-acl2-oracle state)
    (declare (ignore erp))
    (mv (if (stringp input) input nil) state)))

(defun close-mcp-for-loop (mcp-conn state)
  (declare (xargs :stobjs state :verify-guards nil)
           (ignore mcp-conn))
  (mv-let (erp error-value state) (read-acl2-oracle state)
    (declare (ignore erp))
    (mv-let (erp result-value state) (read-acl2-oracle state)
      (declare (ignore erp))
      (mv (if (stringp error-value) error-value nil)
          (if (stringp result-value) result-value "")
          state))))

(defthm stringp-of-provider-response-for-loop
  (stringp (mv-nth 1 (provider-response-for-loop provider-config messages state)))
  :rule-classes (:rewrite :type-prescription))

(defthm natp-or-null-of-provider-usage-for-loop
  (or (natp (mv-nth 2 (provider-response-for-loop provider-config messages state)))
      (null (mv-nth 2 (provider-response-for-loop provider-config messages state))))
  :rule-classes (:rewrite :type-prescription))

(defttag :chat-loop)
(include-raw "chat-loop-raw.lsp" :host-readtable t)


;;;============================================================================
;;; ReAct Loop Implementation
;;;============================================================================

;; Record why a run stopped when the stopping condition is an exhausted resource
;; or step limit rather than an already-recorded error or a completed answer.
(defun finalize-loop-termination (agent-st max-steps)
  "Attach a resource or max-iteration error if the loop stopped for a limit."
  (declare (xargs :verify-guards nil))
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

(defun prepare-provider-action (action response agent-st)
  (declare (xargs :verify-guards nil))
  (if (must-respond-p agent-st)
      (let ((recorded (increment-step (add-assistant-msg response agent-st))))
        (if (agent-action-case action :tool-call)
            (set-error (error-kind-resource-exhausted) recorded)
          (mark-done (update-satisfaction *satisfaction-threshold* recorded))))
    (prepare-react-step action *chat-tool-acl2-evaluate* response agent-st)))

(defthm agent-state-p-of-finalize-loop-termination
  (implies (agent-state-p agent-st)
           (agent-state-p (finalize-loop-termination agent-st max-steps)))
  :hints (("Goal" :in-theory (enable finalize-loop-termination))))

(defthm agent-state-p-of-prepare-provider-action
  (agent-state-p (prepare-provider-action action response agent-st))
  :hints (("Goal" :in-theory (enable prepare-provider-action))))

(defthm finalize-loop-termination-must-respond
  (implies (and (agent-state-p agent-st)
                (or (not (should-continue-p agent-st)) (zp max-steps)))
           (must-respond-p (finalize-loop-termination agent-st max-steps)))
  :hints (("Goal" :in-theory (enable finalize-loop-termination
                                     should-continue-p must-respond-p
                                     has-error-p mark-done set-error))))

(defthm prepare-provider-action-final-answer-must-respond
  (implies (and (agent-action-p action)
                (agent-action-case action :final-answer)
                (stringp response)
                (agent-state-p agent-st))
           (must-respond-p (prepare-provider-action action response agent-st)))
  :hints (("Goal" :in-theory (enable prepare-provider-action
                                     must-respond-p mark-done))))

(defthm must-respond-p-of-set-error
  (implies (not (equal (error-kind-kind err) :none))
           (must-respond-p (set-error err agent-st)))
  :hints (("Goal" :in-theory (enable must-respond-p has-error-p set-error))))

(defthm finalize-loop-termination-preserves-token-budget
  (equal (agent-state->token-budget (finalize-loop-termination agent-st max-steps))
         (agent-state->token-budget agent-st))
  :hints (("Goal" :in-theory (enable finalize-loop-termination mark-done set-error))))

(defthm prepare-provider-action-does-not-increase-token-budget
  (<= (agent-state->token-budget (prepare-provider-action action response agent-st))
      (agent-state->token-budget agent-st))
  :hints (("Goal" :in-theory (enable prepare-provider-action prepare-react-step
                                     react-step increment-step add-assistant-msg
                                     deduct-tool-cost set-error mark-done
                                     update-satisfaction)))
  :rule-classes (:rewrite :linear))

(defthm complete-react-step-preserves-token-budget
  (equal (agent-state->token-budget (complete-react-step action result agent-st))
         (agent-state->token-budget agent-st))
  :hints (("Goal" :in-theory (enable complete-react-step add-tool-result))))

(defthm deduct-llm-token-cost-does-not-increase-budget
  (<= (agent-state->token-budget (deduct-llm-token-cost cost agent-st))
      (agent-state->token-budget agent-st))
  :hints (("Goal" :in-theory (enable deduct-llm-token-cost)))
  :rule-classes (:rewrite :linear))

(defthm finalize-loop-termination-preserves-time-budget
  (equal (agent-state->time-budget (finalize-loop-termination agent-st max-steps))
         (agent-state->time-budget agent-st))
  :hints (("Goal" :in-theory (enable finalize-loop-termination mark-done set-error))))

(defthm prepare-provider-action-does-not-increase-time-budget
  (<= (agent-state->time-budget (prepare-provider-action action response agent-st))
      (agent-state->time-budget agent-st))
  :hints (("Goal" :in-theory (enable prepare-provider-action prepare-react-step
                                     react-step increment-step add-assistant-msg
                                     deduct-tool-cost set-error mark-done
                                     update-satisfaction)))
  :rule-classes (:rewrite :linear))

(defthm complete-react-step-preserves-time-budget
  (equal (agent-state->time-budget (complete-react-step action result agent-st))
         (agent-state->time-budget agent-st))
  :hints (("Goal" :in-theory (enable complete-react-step add-tool-result))))

(defthm deduct-llm-token-cost-preserves-time-budget
  (equal (agent-state->time-budget (deduct-llm-token-cost cost agent-st))
         (agent-state->time-budget agent-st))
  :hints (("Goal" :in-theory (enable deduct-llm-token-cost))))

(defthm finalize-loop-termination-preserves-permissions
  (and (equal (agent-state->file-access (finalize-loop-termination agent-st max-steps))
    (agent-state->file-access agent-st))
  (equal (agent-state->execute-allowed (finalize-loop-termination agent-st max-steps))
    (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :in-theory (enable finalize-loop-termination mark-done set-error))))

(defthm prepare-provider-action-preserves-permissions
  (and (equal (agent-state->file-access (prepare-provider-action action response agent-st))
    (agent-state->file-access agent-st))
  (equal (agent-state->execute-allowed (prepare-provider-action action response agent-st))
    (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :in-theory (enable prepare-provider-action prepare-react-step
            react-step increment-step add-assistant-msg
            deduct-tool-cost set-error mark-done
            update-satisfaction))))

(defthm complete-react-step-preserves-permissions
  (and (equal (agent-state->file-access (complete-react-step action result agent-st))
    (agent-state->file-access agent-st))
  (equal (agent-state->execute-allowed (complete-react-step action result agent-st))
    (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :in-theory (enable complete-react-step add-tool-result))))

(defthm deduct-llm-token-cost-preserves-permissions
  (and (equal (agent-state->file-access (deduct-llm-token-cost cost agent-st))
    (agent-state->file-access agent-st))
  (equal (agent-state->execute-allowed (deduct-llm-token-cost cost agent-st))
    (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :in-theory (enable deduct-llm-token-cost))))

(defthm prepare-provider-action-authorizes-tool-call
  (implies (and (agent-action-p action)
                (agent-action-case action :tool-call)
                (stringp response)
                (agent-state-p agent-st)
                (not (has-error-p (prepare-provider-action action response agent-st))))
           (and (not (must-respond-p agent-st))
                (can-invoke-tool-p
                 *chat-tool-acl2-evaluate*
                 (increment-step (add-assistant-msg response agent-st)))))
  :hints (("Goal"
           :use ((:instance prepare-react-step-authorizes-tool-call
                            (tool *chat-tool-acl2-evaluate*)
                            (assistant-msg response)
                            (st agent-st)))
           :in-theory (e/d (prepare-provider-action has-error-p set-error)
                           (prepare-react-step-authorizes-tool-call
                            can-invoke-tool-p-iff)))))

(defun provider-tool-dispatch-p (action prepared)
  (declare (xargs :verify-guards nil))
  (and (agent-action-case action :tool-call)
       (not (has-error-p prepared))))

(defthm provider-tool-dispatch-requires-authorization
  (implies (and (agent-action-p action)
                (stringp response)
                (agent-state-p agent-st)
                (provider-tool-dispatch-p
                 action (prepare-provider-action action response agent-st)))
           (can-invoke-tool-p
            *chat-tool-acl2-evaluate*
            (increment-step (add-assistant-msg response agent-st))))
  :hints (("Goal" :in-theory (enable provider-tool-dispatch-p))))

(defun react-loop-with-provider (agent-st provider-config mcp-conn max-steps state)
  "Run one verified ReAct turn using a provider and optional ACL2-MCP connection."
  (declare (xargs :stobjs state :measure (nfix max-steps) :verify-guards nil))
  (if (not (should-continue-p agent-st))
      (mv (finalize-loop-termination agent-st max-steps) state)
    (if (zp max-steps)
        (prog2$ (cw "~%[Max steps reached]~%")
                (mv (set-error (error-kind-max-iterations) agent-st) state))
      (mv-let (err response usage state)
      (provider-response-for-loop provider-config (get-messages agent-st) state)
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
                 (prepared (prepare-provider-action action response agent-st)))
            (prog2$ (cw "~%Assistant: ~s0~%" response)
              (cond
               ((has-error-p prepared)
                (prog2$ (cw "~%Tool call blocked by verified permission or budget checks.~%")
                        (mv prepared state)))
               ((not (provider-tool-dispatch-p action prepared))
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

(defthm agent-state-p-of-react-loop-with-provider
  (implies (agent-state-p agent-st)
           (agent-state-p
            (mv-nth 0 (react-loop-with-provider
                       agent-st provider-config mcp-conn max-steps state))))
  :hints (("Goal" :induct (react-loop-with-provider
                            agent-st provider-config mcp-conn max-steps state)
           :in-theory (disable extract-code-block provider-response-for-loop
                               execute-acl2-code-simple
                               finalize-loop-termination prepare-provider-action))))

(defthm react-loop-with-provider-must-respond
  (implies (agent-state-p agent-st)
           (must-respond-p
            (mv-nth 0 (react-loop-with-provider
                       agent-st provider-config mcp-conn max-steps state))))
  :hints (("Goal" :induct (react-loop-with-provider
                            agent-st provider-config mcp-conn max-steps state)
           :in-theory (disable extract-code-block provider-response-for-loop
                               execute-acl2-code-simple
                               finalize-loop-termination prepare-provider-action))))

(defthm react-loop-with-provider-does-not-increase-token-budget
  (<= (agent-state->token-budget
       (mv-nth 0 (react-loop-with-provider
                  agent-st provider-config mcp-conn max-steps state)))
      (agent-state->token-budget agent-st))
  :hints (("Goal" :induct (react-loop-with-provider
                            agent-st provider-config mcp-conn max-steps state)
         :in-theory (e/d (set-error)
                 (extract-code-block provider-response-for-loop
                               execute-acl2-code-simple
                               finalize-loop-termination prepare-provider-action
                               complete-react-step deduct-llm-token-cost
                               complete-react-step-tool-call-adds-result
                               complete-react-step-preserves-state-unless-tool-call))))
  :rule-classes (:rewrite :linear))

(defthm react-loop-with-provider-does-not-increase-time-budget
  (<= (agent-state->time-budget
       (mv-nth 0 (react-loop-with-provider
                  agent-st provider-config mcp-conn max-steps state)))
      (agent-state->time-budget agent-st))
  :hints (("Goal" :induct (react-loop-with-provider
                            agent-st provider-config mcp-conn max-steps state)
           :in-theory (e/d (set-error)
                           (extract-code-block provider-response-for-loop
                            execute-acl2-code-simple
                            finalize-loop-termination prepare-provider-action
                            complete-react-step deduct-llm-token-cost
                            complete-react-step-tool-call-adds-result
                            complete-react-step-preserves-state-unless-tool-call))))
  :rule-classes (:rewrite :linear))

(defthm react-loop-with-provider-preserves-permissions
  (and (equal (agent-state->file-access
               (mv-nth 0 (react-loop-with-provider
                          agent-st provider-config mcp-conn max-steps state)))
              (agent-state->file-access agent-st))
       (equal (agent-state->execute-allowed
               (mv-nth 0 (react-loop-with-provider
                          agent-st provider-config mcp-conn max-steps state)))
              (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :induct (react-loop-with-provider
                            agent-st provider-config mcp-conn max-steps state)
           :in-theory (e/d (set-error)
                           (extract-code-block provider-response-for-loop
                            execute-acl2-code-simple
                            finalize-loop-termination prepare-provider-action
                            complete-react-step deduct-llm-token-cost
                            complete-react-step-tool-call-adds-result
                            complete-react-step-preserves-state-unless-tool-call)))))

(defun reset-agent-turn (agent-st)
  "Reset per-turn control state while preserving conversation and budgets."
  (declare (xargs :verify-guards nil))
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
  (declare (xargs :stobjs state :verify-guards nil))
  (let* ((turn-state (reset-agent-turn agent-st))
         (st-with-user (add-user-msg user-msg turn-state)))
    (react-loop-with-provider st-with-user provider-config mcp-conn
                              (agent-state->max-steps st-with-user) state)))

(defthm agent-state-p-of-chat-turn-with-provider
  (agent-state-p
   (mv-nth 0 (chat-turn-with-provider user-msg agent-st provider-config mcp-conn state)))
  :hints (("Goal" :in-theory (enable chat-turn-with-provider reset-agent-turn))))

(defthm chat-turn-with-provider-does-not-increase-token-budget
  (<= (agent-state->token-budget
       (mv-nth 0 (chat-turn-with-provider user-msg agent-st provider-config mcp-conn state)))
      (agent-state->token-budget agent-st))
  :hints (("Goal" :in-theory (enable chat-turn-with-provider reset-agent-turn add-user-msg)))
  :rule-classes (:rewrite :linear))

(defthm chat-turn-with-provider-does-not-increase-time-budget
  (<= (agent-state->time-budget
       (mv-nth 0 (chat-turn-with-provider user-msg agent-st provider-config mcp-conn state)))
      (agent-state->time-budget agent-st))
  :hints (("Goal" :in-theory (enable chat-turn-with-provider reset-agent-turn add-user-msg)))
  :rule-classes (:rewrite :linear))

(defthm chat-turn-with-provider-preserves-permissions
  (and (equal (agent-state->file-access
               (mv-nth 0 (chat-turn-with-provider user-msg agent-st provider-config mcp-conn state)))
              (agent-state->file-access agent-st))
       (equal (agent-state->execute-allowed
               (mv-nth 0 (chat-turn-with-provider user-msg agent-st provider-config mcp-conn state)))
              (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :in-theory (enable chat-turn-with-provider reset-agent-turn add-user-msg))))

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

(defun interactive-chat-loop-with-provider-fueled
  (agent-st provider-config mcp-conn turns-left state)
  "Run at most TURNS-LEFT interactive chat turns."
  (declare (xargs :stobjs state :measure (nfix turns-left) :verify-guards nil))
  (if (zp turns-left)
      (mv-let (disc-err disc-result state)
        (close-mcp-for-loop mcp-conn state)
        (declare (ignore disc-err disc-result))
        (prog2$ (cw "~%Session turn limit reached.~%")
                (mv agent-st state)))
    (prog2$ (cw "~%You: ")
      (mv-let (input state)
        (read-user-input-for-loop state)
        (if (or (null input)
                (equal input "/exit")
                (equal input "/quit"))
            (mv-let (disc-err disc-result state)
              (close-mcp-for-loop mcp-conn state)
              (declare (ignore disc-err disc-result))
              (prog2$ (cw "~%Goodbye!~%")
                      (mv agent-st state)))
          (mv-let (new-agent state)
            (chat-turn-with-provider input agent-st provider-config mcp-conn state)
            (interactive-chat-loop-with-provider-fueled
             new-agent provider-config mcp-conn (1- turns-left) state)))))))

(defthm agent-state-p-of-interactive-chat-loop-with-provider-fueled
  (implies (agent-state-p agent-st)
           (agent-state-p
            (mv-nth 0 (interactive-chat-loop-with-provider-fueled
                       agent-st provider-config mcp-conn turns-left state))))
  :hints (("Goal" :induct (interactive-chat-loop-with-provider-fueled
                            agent-st provider-config mcp-conn turns-left state)
           :in-theory (disable read-user-input-for-loop close-mcp-for-loop
                               chat-turn-with-provider))))

(defthm interactive-chat-loop-does-not-increase-token-budget
  (<= (agent-state->token-budget
       (mv-nth 0 (interactive-chat-loop-with-provider-fueled
                  agent-st provider-config mcp-conn turns-left state)))
      (agent-state->token-budget agent-st))
  :hints (("Goal" :induct (interactive-chat-loop-with-provider-fueled
                            agent-st provider-config mcp-conn turns-left state)
           :in-theory (disable read-user-input-for-loop close-mcp-for-loop
                               chat-turn-with-provider))))

(defthm interactive-chat-loop-does-not-increase-time-budget
  (<= (agent-state->time-budget
       (mv-nth 0 (interactive-chat-loop-with-provider-fueled
                  agent-st provider-config mcp-conn turns-left state)))
      (agent-state->time-budget agent-st))
  :hints (("Goal" :induct (interactive-chat-loop-with-provider-fueled
                            agent-st provider-config mcp-conn turns-left state)
           :in-theory (disable read-user-input-for-loop close-mcp-for-loop
                               chat-turn-with-provider))))

(defthm interactive-chat-loop-preserves-permissions
  (and (equal (agent-state->file-access
               (mv-nth 0 (interactive-chat-loop-with-provider-fueled
                          agent-st provider-config mcp-conn turns-left state)))
              (agent-state->file-access agent-st))
       (equal (agent-state->execute-allowed
               (mv-nth 0 (interactive-chat-loop-with-provider-fueled
                          agent-st provider-config mcp-conn turns-left state)))
              (agent-state->execute-allowed agent-st)))
  :hints (("Goal" :induct (interactive-chat-loop-with-provider-fueled
                            agent-st provider-config mcp-conn turns-left state)
           :in-theory (disable read-user-input-for-loop close-mcp-for-loop
                               chat-turn-with-provider))))

(defun interactive-chat-loop-aux (agent-st model-id mcp-conn state)
  "Helper for interactive chat loop with code execution."
  (declare (xargs :mode :program :stobjs state))
  (interactive-chat-loop-with-provider-fueled
   agent-st (make-local-provider-config model-id) mcp-conn
   *default-chat-session-turn-limit* state))

(defun interactive-chat-loop-with-provider-aux (agent-st provider-config mcp-conn state)
  "Helper for interactive chat loop with provider config and code execution."
  (declare (xargs :mode :program :stobjs state))
  (interactive-chat-loop-with-provider-fueled
   agent-st provider-config mcp-conn *default-chat-session-turn-limit* state))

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

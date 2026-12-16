; verified-agent.lisp - Verified ReAct Agent in ACL2
; 
; A formally verified agent using FTY types that proves:
; - Permission safety: can-invoke implies tool-permitted
; - Budget bounds: budgets remain non-negative after deductions
; - Termination: agent halts within max-steps
; - Error handling: errors force must-respond
; - State coverage: agent either continues, must respond, or is satisfied
;
; External tools (LLM providers and ACL2-MCP) are runtime adapters.
; ACL2 proves properties about decision logic, not external systems.

(in-package "ACL2")

;;;============================================================================
;;; Part 1: Library Imports
;;;============================================================================

(include-book "centaur/fty/top" :dir :system)
(include-book "std/util/define" :dir :system)
(include-book "llm-types")        ; chat-message-list-p, model-info-p
(include-book "context-manager")  ; add-message, truncate-to-fit, etc.

;;;============================================================================
;;; Part 2: Error Types
;;;============================================================================

;; Structured error kinds for rich error handling
(fty::deftagsum error-kind
  (:none ())
  (:resource-exhausted ())
  (:precondition-failed ((reason stringp)))
  (:tool-error ((tool-name symbolp) (message stringp)))
  (:max-iterations ())
  :layout :list)

;;;============================================================================
;;; Part 3: Tool Specification
;;;============================================================================

;; Tool specification - describes a tool's requirements
(fty::defprod tool-spec
  ((name symbolp)
   (required-access natp :default 0)      ; 0=none, 1=read, 2=read-write
   (requires-execute booleanp :default nil)
   (token-cost natp :default 0)
   (time-cost natp :default 0))
  :layout :list)

;;;============================================================================
;;; Part 4: Agent State
;;;============================================================================

;; Core agent state - tracks resources, permissions, conversation, and status
(fty::defprod agent-state
  (;; Step and resource management
   (step-counter natp :default 0)
   (max-steps natp :default 100)
   (token-budget natp :default 10000)
   (time-budget natp :default 3600)
   ;; Permissions
   (file-access natp :default 0)          ; granted access level (0/1/2)
   (execute-allowed booleanp :default nil)
   ;; Conversation history (for LLM context)
   (messages chat-message-list-p :default nil)
   (max-context-tokens natp :default 8000) ; from model-info->loaded-context-length
   (system-prompt stringp :default "")     ; cached for reference
   ;; Completion status
   (satisfaction natp :default 0)         ; 0-100 scale
   (done booleanp :default nil)
   (error-state error-kind-p :default '(:none)))
  :layout :list)

;;;============================================================================
;;; Part 5: Action Types  
;;;============================================================================

;; Actions the agent can take
(fty::deftagsum agent-action
  (:tool-call ((tool-name symbolp) (query stringp)))
  (:final-answer ((answer stringp)))
  (:no-action ())
  :layout :list)

;;;============================================================================
;;; Part 6: Constants
;;;============================================================================

(defconst *satisfaction-threshold* 100)

;; Access level constants
(defconst *access-none* 0)
(defconst *access-read* 1)
(defconst *access-read-write* 2)

;;;============================================================================
;;; Part 7: Pure Decision Functions
;;;============================================================================

;; Check if granted access is sufficient for required access
(define access-sufficient-p ((required natp) (granted natp))
  :returns (result booleanp)
  (<= required granted))

;; Check if tool permissions are satisfied
(define tool-permitted-p ((tool tool-spec-p) (st agent-state-p))
  :returns (result booleanp)
  (b* ((required-access (tool-spec->required-access tool))
       (requires-exec (tool-spec->requires-execute tool))
       (granted-access (agent-state->file-access st))
       (exec-allowed (agent-state->execute-allowed st)))
    (and (access-sufficient-p required-access granted-access)
         (or (not requires-exec) exec-allowed))))

;; Check if budget is sufficient for tool
(define tool-budget-sufficient-p ((tool tool-spec-p) (st agent-state-p))
  :returns (result booleanp)
  (b* ((token-cost (tool-spec->token-cost tool))
       (time-cost (tool-spec->time-cost tool))
       (token-budget (agent-state->token-budget st))
       (time-budget (agent-state->time-budget st)))
    (and (<= token-cost token-budget)
         (<= time-cost time-budget))))

;; Combined check: can we invoke this tool?
(define can-invoke-tool-p ((tool tool-spec-p) (st agent-state-p))
  :returns (result booleanp)
  (and (tool-permitted-p tool st)
       (tool-budget-sufficient-p tool st)))

;; Check if agent has an error
(define has-error-p ((st agent-state-p))
  :returns (result booleanp)
  (not (equal (error-kind-kind (agent-state->error-state st)) :none)))

;; Check if agent must respond (cannot continue)
(define must-respond-p ((st agent-state-p))
  :returns (result booleanp)
  (or (agent-state->done st)
      (has-error-p st)
      (>= (agent-state->step-counter st)
          (agent-state->max-steps st))
      (= (agent-state->token-budget st) 0)
      (= (agent-state->time-budget st) 0)))

;; Check if agent should continue (has budget and not satisfied)
(define should-continue-p ((st agent-state-p))
  :returns (result booleanp)
  (and (not (must-respond-p st))
       (< (agent-state->satisfaction st) *satisfaction-threshold*)))

;; Remaining steps (for termination measure)
(define remaining-steps ((st agent-state-p))
  :returns (n natp)
  (nfix (- (agent-state->max-steps st)
           (agent-state->step-counter st))))

;;;============================================================================
;;; Part 8: State Transition Functions
;;;============================================================================

;; Deduct tool cost from budgets
(define deduct-tool-cost ((tool tool-spec-p) (st agent-state-p))
  :returns (new-st agent-state-p)
  (b* ((token-cost (tool-spec->token-cost tool))
       (time-cost (tool-spec->time-cost tool))
       (old-tokens (agent-state->token-budget st))
       (old-time (agent-state->time-budget st)))
    (change-agent-state st
      :token-budget (nfix (- old-tokens token-cost))
      :time-budget (nfix (- old-time time-cost)))))

;; Increment step counter
(define increment-step ((st agent-state-p))
  :returns (new-st agent-state-p)
  (change-agent-state st
    :step-counter (1+ (agent-state->step-counter st))))

;; Update satisfaction level
(define update-satisfaction ((new-sat natp) (st agent-state-p))
  :returns (new-st agent-state-p)
  (change-agent-state st :satisfaction new-sat))

;; Mark agent as done
(define mark-done ((st agent-state-p))
  :returns (new-st agent-state-p)
  (change-agent-state st :done t))

;; Set error state
(define set-error ((err error-kind-p) (st agent-state-p))
  :returns (new-st agent-state-p)
  (change-agent-state st :error-state err))

;; ------------------------------
;; Conversation State Functions
;; ------------------------------

;; Initialize conversation with system prompt in agent state
(define init-agent-conversation ((system-prompt stringp) (st agent-state-p))
  :returns (new-st agent-state-p)
  (b* ((max-ctx (agent-state->max-context-tokens st))
       (init-msgs (init-conversation system-prompt max-ctx)))
    (change-agent-state st
      :system-prompt system-prompt
      :messages init-msgs)))

;; Add user message to conversation
(define add-user-msg ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p)
  (b* ((max-ctx (agent-state->max-context-tokens st))
       (old-msgs (agent-state->messages st))
       (new-msgs (add-user-message content old-msgs max-ctx)))
    (change-agent-state st :messages new-msgs)))

;; Add assistant message to conversation
(define add-assistant-msg ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p)
  (b* ((max-ctx (agent-state->max-context-tokens st))
       (old-msgs (agent-state->messages st))
       (new-msgs (add-assistant-message content old-msgs max-ctx)))
    (change-agent-state st :messages new-msgs)))

;; Add tool result to conversation (with output truncation)
(define add-tool-result ((content stringp) (st agent-state-p))
  :returns (new-st agent-state-p)
  (b* ((max-ctx (agent-state->max-context-tokens st))
       (old-msgs (agent-state->messages st))
       ;; Pass t for truncate-output-p to truncate long tool outputs
       (new-msgs (add-tool-message content old-msgs max-ctx t)))
    (change-agent-state st :messages new-msgs)))

;; Get messages for LLM call
(define get-messages ((st agent-state-p))
  :returns (msgs chat-message-list-p)
  (agent-state->messages st))

;; Check if conversation has room for more messages
(define conversation-has-room-p ((st agent-state-p))
  :returns (result booleanp)
  (b* ((max-ctx (agent-state->max-context-tokens st))
       (current-msgs (agent-state->messages st)))
    (messages-fit-p current-msgs max-ctx)))

;; ------------------------------
;; Conversation Preservation Lemmas
;; Adding messages only changes :messages, preserving other state
;; ------------------------------

;; Helper to prove that conversation functions preserve must-respond-p fields
(defthm add-assistant-msg-preserves-done
  (equal (agent-state->done (add-assistant-msg content st))
         (agent-state->done st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

(defthm add-assistant-msg-preserves-error-state
  (equal (agent-state->error-state (add-assistant-msg content st))
         (agent-state->error-state st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

(defthm add-assistant-msg-preserves-step-counter
  (equal (agent-state->step-counter (add-assistant-msg content st))
         (agent-state->step-counter st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

(defthm add-assistant-msg-preserves-max-steps
  (equal (agent-state->max-steps (add-assistant-msg content st))
         (agent-state->max-steps st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

(defthm add-assistant-msg-preserves-token-budget
  (equal (agent-state->token-budget (add-assistant-msg content st))
         (agent-state->token-budget st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

(defthm add-assistant-msg-preserves-time-budget
  (equal (agent-state->time-budget (add-assistant-msg content st))
         (agent-state->time-budget st))
  :hints (("Goal" :in-theory (enable add-assistant-msg))))

;; Derived theorem: add-assistant-msg preserves has-error-p
(defthm add-assistant-msg-preserves-has-error-p
  (equal (has-error-p (add-assistant-msg content st))
         (has-error-p st))
  :hints (("Goal" :in-theory (enable has-error-p))))

;; Key theorem: add-assistant-msg preserves must-respond-p
(defthm add-assistant-msg-preserves-must-respond-p
  (equal (must-respond-p (add-assistant-msg content st))
         (must-respond-p st))
  :hints (("Goal" :in-theory (enable must-respond-p))))

;; Same lemmas for add-tool-result
(defthm add-tool-result-preserves-done
  (equal (agent-state->done (add-tool-result content st))
         (agent-state->done st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-error-state
  (equal (agent-state->error-state (add-tool-result content st))
         (agent-state->error-state st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-step-counter
  (equal (agent-state->step-counter (add-tool-result content st))
         (agent-state->step-counter st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-max-steps
  (equal (agent-state->max-steps (add-tool-result content st))
         (agent-state->max-steps st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-token-budget
  (equal (agent-state->token-budget (add-tool-result content st))
         (agent-state->token-budget st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-time-budget
  (equal (agent-state->time-budget (add-tool-result content st))
         (agent-state->time-budget st))
  :hints (("Goal" :in-theory (enable add-tool-result))))

(defthm add-tool-result-preserves-has-error-p
  (equal (has-error-p (add-tool-result content st))
         (has-error-p st))
  :hints (("Goal" :in-theory (enable has-error-p))))

;;;============================================================================
;;; Part 9: ReAct Step Function
;;;============================================================================

;; Execute one ReAct step: process action and update state
(define react-step ((action agent-action-p) (tool tool-spec-p) (st agent-state-p))
  :returns (new-st agent-state-p)
  :guard (not (must-respond-p st))
  (b* ((st (increment-step st)))
    (agent-action-case action
      :tool-call
      (if (can-invoke-tool-p tool st)
          (deduct-tool-cost tool st)
        (set-error (error-kind-precondition-failed 
                     "Tool not permitted or insufficient budget")
                   st))
      :final-answer
      (mark-done (update-satisfaction *satisfaction-threshold* st))
      :no-action
      st))
  :guard-hints (("Goal" :in-theory (enable must-respond-p))))

;; Execute ReAct step with conversation management
;; Record the assistant response and apply verified state transitions before
;; any external tool is invoked.
(define prepare-react-step ((action agent-action-p)
                            (tool tool-spec-p)
                            (assistant-msg stringp)
                            (st agent-state-p))
  :returns (new-st agent-state-p)
  :guard (not (must-respond-p st))
  (react-step action tool (add-assistant-msg assistant-msg st))
  :guard-hints (("Goal" :in-theory (enable must-respond-p react-step))))

;; Record the external tool result after the prepared step authorized it.
(define complete-react-step ((action agent-action-p)
                             (tool-result stringp)
                             (st agent-state-p))
  :returns (new-st agent-state-p)
  (if (and (agent-action-case action :tool-call)
           (not (has-error-p st)))
      (add-tool-result tool-result st)
    (agent-state-fix st)))

;; A runtime may call the external tool only after this preflight succeeds.
(defthm prepare-react-step-authorizes-tool-call
  (implies (and (agent-action-p action)
                (agent-action-case action :tool-call)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st)
                (not (must-respond-p st))
                (not (has-error-p
                      (prepare-react-step action tool assistant-msg st))))
           (can-invoke-tool-p
            tool
            (increment-step (add-assistant-msg assistant-msg st))))
    :hints (("Goal" :in-theory
      (enable prepare-react-step react-step has-error-p set-error
        can-invoke-tool-p tool-permitted-p
        tool-budget-sufficient-p))))

;; React steps always advance the step counter exactly once.
(defthm react-step-step-counter
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (agent-state-p st))
           (equal (agent-state->step-counter (react-step action tool st))
                  (1+ (agent-state->step-counter st))))
  :hints (("Goal" :in-theory (enable react-step increment-step
                                      deduct-tool-cost set-error mark-done
                                      update-satisfaction))))

(defthm prepare-react-step-step-counter
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st))
           (equal (agent-state->step-counter
                   (prepare-react-step action tool assistant-msg st))
                  (1+ (agent-state->step-counter st))))
  :hints (("Goal" :in-theory (enable prepare-react-step
                                      react-step-step-counter))))

(defthm prepare-react-step-max-steps
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st))
           (equal (agent-state->max-steps
                   (prepare-react-step action tool assistant-msg st))
                  (agent-state->max-steps st)))
  :hints (("Goal" :in-theory (enable prepare-react-step react-step
                                      increment-step deduct-tool-cost
                                      set-error mark-done
                                      update-satisfaction))))

;; Exact error behavior for a tool-call preflight.
(defthm prepare-react-step-tool-call-has-error-iff
  (implies (and (agent-action-p action)
                (agent-action-case action :tool-call)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st)
                (not (must-respond-p st)))
           (equal (has-error-p
                   (prepare-react-step action tool assistant-msg st))
                  (not (can-invoke-tool-p
                        tool
                        (increment-step
                         (add-assistant-msg assistant-msg st))))))
  :hints (("Goal" :in-theory
           (enable prepare-react-step react-step has-error-p must-respond-p set-error
                   can-invoke-tool-p tool-permitted-p
                   tool-budget-sufficient-p deduct-tool-cost
                   increment-step add-assistant-msg))))

;; A final answer marks the agent done and forces it to respond.
(defthm prepare-react-step-final-answer-marks-done
  (implies (and (agent-action-p action)
                (agent-action-case action :final-answer)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st))
           (and (agent-state->done
                 (prepare-react-step action tool assistant-msg st))
                (must-respond-p
                 (prepare-react-step action tool assistant-msg st))))
  :hints (("Goal" :in-theory
           (enable prepare-react-step react-step mark-done
                   update-satisfaction must-respond-p))))

;; Completing an error-free tool call records its result.
(defthm complete-react-step-tool-call-adds-result
  (implies (and (agent-action-p action)
                (agent-action-case action :tool-call)
                (stringp tool-result)
                (agent-state-p st)
                (not (has-error-p st)))
           (equal (complete-react-step action tool-result st)
                  (add-tool-result tool-result st)))
  :hints (("Goal" :in-theory (enable complete-react-step))))

;; Completing a non-tool action or a failed preflight leaves the state alone.
(defthm complete-react-step-preserves-state-unless-tool-call
  (implies (and (agent-action-p action)
                (stringp tool-result)
                (agent-state-p st)
                (or (not (agent-action-case action :tool-call))
                    (has-error-p st)))
           (equal (complete-react-step action tool-result st)
                  (agent-state-fix st)))
  :hints (("Goal" :in-theory (enable complete-react-step))))

;; Completing a step never changes the done/error/step bookkeeping.
(defthm complete-react-step-preserves-done
  (implies (and (agent-action-p action)
                (stringp tool-result)
                (agent-state-p st))
           (equal (agent-state->done
                   (complete-react-step action tool-result st))
                  (agent-state->done st)))
  :hints (("Goal" :in-theory (enable complete-react-step))))

(defthm complete-react-step-preserves-error-state
  (implies (and (agent-action-p action)
                (stringp tool-result)
                (agent-state-p st))
           (equal (agent-state->error-state
                   (complete-react-step action tool-result st))
                  (agent-state->error-state st)))
  :hints (("Goal" :in-theory (enable complete-react-step))))

(defthm complete-react-step-preserves-step-counter
  (implies (and (agent-action-p action)
                (stringp tool-result)
                (agent-state-p st))
           (equal (agent-state->step-counter
                   (complete-react-step action tool-result st))
                  (agent-state->step-counter st)))
  :hints (("Goal" :in-theory (enable complete-react-step))))

;; Convenience transition for pure callers that already have a tool result.
(define react-step-with-conversation ((action agent-action-p)
                                      (tool tool-spec-p)
                                      (assistant-msg stringp)
                                      (tool-result stringp)
                                      (st agent-state-p))
  :returns (new-st agent-state-p)
  :guard (not (must-respond-p st))
  (complete-react-step
   action tool-result
   (prepare-react-step action tool assistant-msg st))
  :guard-hints (("Goal" :in-theory (enable must-respond-p prepare-react-step))))

;;;============================================================================
;;; Part 10: Core Safety Theorems
;;;============================================================================

;; Theorem: can-invoke implies tool-permitted (permission safety)
(defthm permission-safety
  (implies (and (tool-spec-p tool)
                (agent-state-p st)
                (can-invoke-tool-p tool st))
           (tool-permitted-p tool st))
  :hints (("Goal" :in-theory (enable can-invoke-tool-p))))

;; Theorem: budgets remain non-negative after deduction
(defthm budget-bounds-after-deduct
  (implies (and (tool-spec-p tool)
                (agent-state-p st))
           (and (natp (agent-state->token-budget (deduct-tool-cost tool st)))
                (natp (agent-state->time-budget (deduct-tool-cost tool st)))))
  :hints (("Goal" :in-theory (enable deduct-tool-cost))))

;; Exact post-deduction budgets: saturating subtraction never has another case.
(defthm deduct-tool-cost-token-budget
  (implies (and (tool-spec-p tool)
                (agent-state-p st))
           (equal (agent-state->token-budget (deduct-tool-cost tool st))
                  (nfix (- (agent-state->token-budget st)
                           (tool-spec->token-cost tool)))))
  :hints (("Goal" :in-theory (enable deduct-tool-cost))))

(defthm deduct-tool-cost-time-budget
  (implies (and (tool-spec-p tool)
                (agent-state-p st))
           (equal (agent-state->time-budget (deduct-tool-cost tool st))
                  (nfix (- (agent-state->time-budget st)
                           (tool-spec->time-cost tool)))))
  :hints (("Goal" :in-theory (enable deduct-tool-cost))))

;; Deduction cannot increase either budget.
(defthm deduct-tool-cost-does-not-increase-budgets
  (implies (and (tool-spec-p tool)
                (agent-state-p st))
           (and (<= (agent-state->token-budget (deduct-tool-cost tool st))
                    (agent-state->token-budget st))
                (<= (agent-state->time-budget (deduct-tool-cost tool st))
                    (agent-state->time-budget st))))
  :hints (("Goal" :in-theory (enable deduct-tool-cost)))
  :rule-classes :linear)

;; When a tool is authorized its cost is actually subtracted exactly.
(defthm deduct-tool-cost-exact-when-authorized
  (implies (and (tool-spec-p tool)
                (agent-state-p st)
                (can-invoke-tool-p tool st))
           (and (equal (agent-state->token-budget (deduct-tool-cost tool st))
                       (- (agent-state->token-budget st)
                          (tool-spec->token-cost tool)))
                (equal (agent-state->time-budget (deduct-tool-cost tool st))
                       (- (agent-state->time-budget st)
                          (tool-spec->time-cost tool)))))
  :hints (("Goal" :in-theory (enable deduct-tool-cost
                                      can-invoke-tool-p
                                      tool-budget-sufficient-p))))

;; Full characterization of authorization.
(defthm can-invoke-tool-p-iff
  (implies (and (tool-spec-p tool)
                (agent-state-p st))
           (equal (can-invoke-tool-p tool st)
                  (and (access-sufficient-p
                        (tool-spec->required-access tool)
                        (agent-state->file-access st))
                       (or (not (tool-spec->requires-execute tool))
                           (agent-state->execute-allowed st))
                       (<= (tool-spec->token-cost tool)
                           (agent-state->token-budget st))
                       (<= (tool-spec->time-cost tool)
                           (agent-state->time-budget st)))))
  :hints (("Goal" :in-theory (enable can-invoke-tool-p
                                      tool-permitted-p
                                      tool-budget-sufficient-p
                                      access-sufficient-p))))

;; Theorem: step counter increases after increment
(defthm step-increases-after-increment
  (implies (agent-state-p st)
           (> (agent-state->step-counter (increment-step st))
              (agent-state->step-counter st)))
  :hints (("Goal" :in-theory (enable increment-step))))

;; Theorem: reaching max-steps forces must-respond (termination bound)
(defthm termination-by-max-steps
  (implies (and (agent-state-p st)
                (>= (agent-state->step-counter st)
                    (agent-state->max-steps st)))
           (must-respond-p st))
  :hints (("Goal" :in-theory (enable must-respond-p))))

;; Theorem: agent state partitions into continue/respond/satisfied
(defthm continue-respond-partition
  (implies (agent-state-p st)
           (or (must-respond-p st)
               (should-continue-p st)
               (>= (agent-state->satisfaction st) *satisfaction-threshold*)))
  :hints (("Goal" :in-theory (enable must-respond-p should-continue-p)))
  :rule-classes nil)

;; Strengthened form: exactly one of respond, continue, or satisfied applies.
(defthm continue-respond-partition-exclusive
  (implies (agent-state-p st)
           (let ((respond (must-respond-p st))
                 (continue (should-continue-p st))
                 (satisfied (and (not (must-respond-p st))
                                 (>= (agent-state->satisfaction st)
                                     *satisfaction-threshold*))))
             (and (or respond continue satisfied)
                  (not (and respond continue))
                  (not (and respond satisfied))
                  (not (and continue satisfied)))))
  :hints (("Goal" :in-theory (enable must-respond-p should-continue-p)))
  :rule-classes nil)

;; Continuing always leaves at least one step of fuel.
(defthm should-continue-implies-positive-remaining-steps
  (implies (and (agent-state-p st)
                (should-continue-p st))
           (< 0 (remaining-steps st)))
  :hints (("Goal" :in-theory (enable should-continue-p
                                      must-respond-p
                                      remaining-steps))))

;; Preparing a React step consumes exactly one unit of remaining fuel.
(defthm remaining-steps-decreases-after-prepare-react-step
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (agent-state-p st)
                (< (agent-state->step-counter st)
                   (agent-state->max-steps st)))
           (< (remaining-steps
               (prepare-react-step action tool assistant-msg st))
              (remaining-steps st)))
  :hints (("Goal" :in-theory (enable remaining-steps
                                      prepare-react-step-step-counter
                                      prepare-react-step-max-steps))))

;; Theorem: error state forces must-respond
(defthm error-state-forces-must-respond
  (implies (and (agent-state-p st)
                (has-error-p st))
           (must-respond-p st))
  :hints (("Goal" :in-theory (enable must-respond-p has-error-p))))

;; Theorem: remaining steps decreases (for termination proofs)
(defthm remaining-steps-decreases-after-increment
  (implies (and (agent-state-p st)
                (< (agent-state->step-counter st)
                   (agent-state->max-steps st)))
           (< (remaining-steps (increment-step st))
              (remaining-steps st)))
  :hints (("Goal" :in-theory (enable remaining-steps increment-step))))

;;;============================================================================
;;; Part 11: State Preservation Theorems
;;;============================================================================

;; All state transitions preserve agent-state-p (auto-proved by FTY)
;; Explicitly stated for documentation:

(defthm deduct-preserves-agent-state
  (implies (and (tool-spec-p tool) (agent-state-p st))
           (agent-state-p (deduct-tool-cost tool st))))

(defthm increment-preserves-agent-state
  (implies (agent-state-p st)
           (agent-state-p (increment-step st))))

(defthm update-satisfaction-preserves-agent-state
  (implies (and (natp new-sat) (agent-state-p st))
           (agent-state-p (update-satisfaction new-sat st))))

(defthm mark-done-preserves-agent-state
  (implies (agent-state-p st)
           (agent-state-p (mark-done st))))

(defthm set-error-preserves-agent-state
  (implies (and (error-kind-p err) (agent-state-p st))
           (agent-state-p (set-error err st))))

(defthm react-step-preserves-agent-state
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (agent-state-p st))
           (agent-state-p (react-step action tool st))))
;; Conversation state transition preservations

(defthm init-agent-conversation-preserves-agent-state
  (implies (and (stringp system-prompt) (agent-state-p st))
           (agent-state-p (init-agent-conversation system-prompt st))))

(defthm add-user-msg-preserves-agent-state
  (implies (and (stringp content) (agent-state-p st))
           (agent-state-p (add-user-msg content st))))

(defthm add-assistant-msg-preserves-agent-state
  (implies (and (stringp content) (agent-state-p st))
           (agent-state-p (add-assistant-msg content st))))

(defthm add-tool-result-preserves-agent-state
  (implies (and (stringp content) (agent-state-p st))
           (agent-state-p (add-tool-result content st))))

(defthm react-step-with-conversation-preserves-agent-state
  (implies (and (agent-action-p action)
                (tool-spec-p tool)
                (stringp assistant-msg)
                (stringp tool-result)
                (agent-state-p st))
           (agent-state-p (react-step-with-conversation 
                           action tool assistant-msg tool-result st))))
; Chat Unsloth - Interactive Chat with Unsloth Desktop
; ===================================================
; Unsloth Desktop runs on the host and exposes an OpenAI-compatible API at
; http://host.docker.internal:8888/v1.
;
; The API key is NOT stored in this repository. It is read from the
; UNSLOTH_API_KEY environment variable. In the dev container, the host value
; is forwarded by .devcontainer/devcontainer.json via ${localEnv:...}.
;
; On the host (e.g. in ~/.zshrc or before launching VS Code):
;   export UNSLOTH_API_KEY="..."
;   export UNSLOTH_MODEL="..."      ; model id from (unsloth-list-models state)
;
; Usage:
;   cd src
;   acl2
;   (ld "chat-unsloth.lisp")
;   (unsloth-list-models state)     ; check connectivity and model ids
;   (chat-unsloth state)

(in-package "ACL2")

;;;============================================================================
;;; Load common definitions
;;;============================================================================

(include-book "chat-lib"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador)
                      (:http-json) (:llm-client) (:mcp-client)))

;;;============================================================================
;;; Environment-based Configuration
;;;============================================================================

(defconst *unsloth-default-model* "default")

;; Treat missing values (and unexpanded devcontainer placeholders such as
;; "${localEnv:UNSLOTH_MODEL}") as empty.
(defun unsloth-env-value (val)
  (declare (xargs :mode :program))
  (if (and (stringp val)
           (> (length val) 0)
           (not (eql (char val 0) #\$)))
      val
    ""))

(defun unsloth-provider-config-from-env (state)
  "Build the Unsloth provider config from UNSLOTH_API_KEY/UNSLOTH_MODEL.
   Returns (mv error config state). The API key is never hardcoded."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp api-key-raw state)
    (getenv$ "UNSLOTH_API_KEY" state)
    (declare (ignore erp))
    (mv-let (erp2 model-raw state)
      (getenv$ "UNSLOTH_MODEL" state)
      (declare (ignore erp2))
      (let* ((api-key (unsloth-env-value api-key-raw))
             (model-raw-value (unsloth-env-value model-raw))
             (model (if (equal model-raw-value "")
                        *unsloth-default-model*
                      model-raw-value)))
        (if (equal api-key "")
            (mv (concatenate 'string
                             "UNSLOTH_API_KEY is not set. Export it on the "
                             "host (the devcontainer forwards it via "
                             "${localEnv:UNSLOTH_API_KEY}).")
                (make-unsloth-provider-config api-key model)
                state)
          (mv nil
              (make-unsloth-provider-config api-key model)
              state))))))

;;;============================================================================
;;; Model Discovery
;;;============================================================================

(defun unsloth-list-models (state)
  "List model ids available from Unsloth Desktop (uses UNSLOTH_API_KEY).
   Returns (mv error models state)."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp config state)
    (unsloth-provider-config-from-env state)
    (if erp
        (mv erp nil state)
      (let* ((api-key (llm-provider-config->api-key config))
             (headers (list (cons "Accept" "application/json")
                            (cons "Authorization"
                                  (concatenate 'string "Bearer " api-key)))))
        (mv-let (http-err body status-raw state)
          (get-json *unsloth-models-endpoint* headers
                    *llm-connect-timeout* *llm-read-timeout* state)
          (let ((status (nfix status-raw)))
            (cond
             (http-err (mv http-err nil state))
             ((not (http-success-p status))
              (mv (concatenate 'string "HTTP error: status "
                               (coerce (explode-nonnegative-integer status 10 nil)
                                       'string))
                  nil
                  state))
             (t (mv nil (parse-models-response body) state)))))))))

;;;============================================================================
;;; Main Entry Point
;;;============================================================================

(defun chat-unsloth (state)
  "Start an interactive chat session with Unsloth Desktop.
   Reads UNSLOTH_API_KEY (required) and UNSLOTH_MODEL from the environment."
  (declare (xargs :mode :program :stobjs state))
  (mv-let (erp config state)
    (unsloth-provider-config-from-env state)
    (if erp
        (prog2$ (cw "~%Unsloth error: ~s0~%~%" erp)
                (mv *initial-chat-state* state))
      (interactive-chat-loop-with-provider
       *initial-chat-state* config state))))

;;;============================================================================
;;; Usage Instructions
;;;============================================================================

(value-triple
 (cw "~%Unsloth chat loaded.~%Run: (unsloth-list-models state) then (chat-unsloth state)~%~%"))

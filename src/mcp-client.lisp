; MCP Client -- HTTP client for Model Context Protocol 2.x
;
; Copyright (C) 2025
;
; License: See LICENSE file
;
; Author: AI Assistant with human guidance
;
; This book provides an MCP 2.x client for calling tools on an MCP server
; via Streamable HTTP.  The 2026-07-28 protocol is stateless per request:
; each POST carries the protocol/client envelope in params._meta and uses
; mcp-protocol-version, mcp-method, and mcp-name headers, with no initialize
; handshake or Mcp-Session-Id transport session.
;
; DESIGN: The MCP connection encapsulates:
;   1. The HTTP endpoint
;   2. An optional persistent ACL2 session (for fast code execution)
;
; The agent logic sees only an opaque mcp-connection - no session IDs exposed.
; To use multiple ACL2 sessions, create multiple mcp-connections.

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(in-package "ACL2")

(include-book "http-json" 
              :ttags ((:quicklisp) (:quicklisp.dexador) (:http-json)))
(include-book "kestrel/json-parser/parse-json-file" :dir :system)
(include-book "std/strings/cat" :dir :system)
(include-book "std/strings/explode-nonnegative-integer" :dir :system)
(include-book "std/util/bstar" :dir :system)
(include-book "std/util/define" :dir :system)
(include-book "centaur/fty/top" :dir :system)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Configuration
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Default MCP 2.x Streamable HTTP endpoint
(defconst *mcp-default-endpoint* 
  "http://localhost:8000/mcp")

(defconst *mcp-protocol-version* "2026-07-28")

(defconst *mcp-connect-timeout* 10)   ; seconds
(defconst *mcp-read-timeout* 60)      ; seconds (higher for ACL2 operations)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; MCP Connection Type (FTY)
;;
;; An MCP connection encapsulates:
;;   - endpoint: URL of the MCP server
;;   - acl2-session-id: Persistent ACL2 process session (for fast execution)
;;
;; Agent code treats this as opaque. Multiple connections = multiple sessions.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod mcp-connection
  ((endpoint stringp :default "")
   (acl2-session-id stringp :default ""))
  :tag :mcp-connection
  :layout :tree)

;; Predicate for a valid connection (has a non-empty endpoint)
(define mcp-connection-valid-p ((conn mcp-connection-p))
  :returns (valid booleanp)
  (not (equal (mcp-connection->endpoint conn) "")))

;; Check if connection has a persistent ACL2 session
(define mcp-connection-has-acl2-session-p ((conn mcp-connection-p))
  :returns (has-session booleanp)
  (not (equal (mcp-connection->acl2-session-id conn) "")))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; MCP Result Type
;;
;; MCP tool results contain either content or an error.
;; We use two separate string fields rather than maybe-stringp for simplicity.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(fty::defprod mcp-result
  ((has-error booleanp :default nil)
   (error stringp :default "")
   (content stringp :default ""))
  :tag :mcp-result
  :layout :tree)

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; JSON-RPC 2.0 Serialization Stubs
;;
;; These are replaced by raw Lisp implementations via include-raw.
;; MCP uses JSON-RPC 2.0 format:
;; Request:  {"jsonrpc":"2.0","method":"tools/call","params":{...},"id":1}
;; Response: {"jsonrpc":"2.0","result":{...},"id":1} 
;;       or: {"jsonrpc":"2.0","error":{"code":...,"message":...},"id":1}
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Serialize an MCP 2.x tools/call request to JSON-RPC 2.0.
(defun serialize-mcp-tool-call (tool-name args-json request-id protocol-version)
  (declare (xargs :guard (and (stringp tool-name)
                              (stringp args-json)
                              (natp request-id)
                              (stringp protocol-version)))
           (ignore tool-name args-json request-id protocol-version))
  (prog2$ (er hard? 'serialize-mcp-tool-call "Raw Lisp definition not installed?")
          "{}"))

(defthm stringp-of-serialize-mcp-tool-call
  (stringp (serialize-mcp-tool-call tool-name args-json request-id protocol-version)))

;; Parse MCP JSON-RPC response, extract result content or error
;; Returns (cons error-or-nil content-string)
(defun parse-mcp-response-raw (json)
  (declare (xargs :guard (stringp json))
           (ignore json))
  (prog2$ (er hard? 'parse-mcp-response-raw "Raw Lisp definition not installed?")
          (cons "Raw Lisp not loaded" "")))

(defthm consp-of-parse-mcp-response-raw
  (consp (parse-mcp-response-raw json)))

;; Wrapper that returns mcp-result
(define parse-mcp-response ((json stringp))
  :returns (result mcp-result-p)
  (b* ((raw (parse-mcp-response-raw json))
       (err (car raw))
       (content (if (stringp (cdr raw)) (cdr raw) "")))
    (make-mcp-result :has-error (if (stringp err) t nil)
                     :error (if (stringp err) err "")
                     :content content)))

;; Build JSON object from key-value pairs (all string values)
(defun serialize-string-args (pairs)
  (declare (xargs :guard (alistp pairs))
           (ignore pairs))
  (prog2$ (er hard? 'serialize-string-args "Raw Lisp definition not installed?")
          "{}"))

(defthm stringp-of-serialize-string-args
  (stringp (serialize-string-args pairs)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Trust tag and raw Lisp inclusion
;;
;; IMPORTANT: This MUST come before any functions that call the raw Lisp
;; implementations, otherwise compiled code uses logical stubs.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defttag :mcp-client)

(include-raw "mcp-client-raw.lsp")

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Internal Helpers
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

;; Helper to check if HTTP status indicates success (2xx)
(define mcp-http-success-p ((status natp))
  :returns (success booleanp)
  (and (>= status 200)
       (< status 300)))

;; Request IDs are allocated through an ACL2 state global so each JSON-RPC
;; call gets a fresh numeric ID.
(defun next-mcp-request-id (state)
  (declare (xargs :mode :program :stobjs state))
  (let* ((current (nfix (f-get-global 'mcp-request-id state)))
         (next (1+ current))
         (state (f-put-global 'mcp-request-id next state)))
    (mv next state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Internal: Raw Tool Call
;;
;; Low-level tool call using the stateless MCP 2.x per-request envelope.
;; Used internally by mcp-connect to start the ACL2 session.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun mcp-call-tool-raw (endpoint tool-name args state)
  "Call MCP tool using the MCP 2.x stateless HTTP protocol.
   Returns (mv err content state)."
  (declare (xargs :guard (and (stringp endpoint)
                              (stringp tool-name)
                              (alistp args))
                  :stobjs state
                  :mode :program))
  (b* ((args-json (serialize-string-args args))
       ((mv request-id state) (next-mcp-request-id state))
       (request-json (serialize-mcp-tool-call tool-name args-json
                                              request-id
                                              *mcp-protocol-version*))
       ;; MCP 2026-07-28 routing headers: method + name are mirrored in HTTP.
       (headers (list (cons "Content-Type" "application/json; charset=utf-8")
                      (cons "Accept" "application/json, text/event-stream")
                      (cons "mcp-protocol-version" *mcp-protocol-version*)
                      (cons "mcp-method" "tools/call")
                      (cons "mcp-name" tool-name)))
       
       ((mv http-err body status-raw state)
        (post-json endpoint request-json headers 
                   *mcp-connect-timeout* *mcp-read-timeout* state))
       
       (status (nfix status-raw))
       
       ((when http-err)
        (mv (str::cat "MCP HTTP error: " http-err) "" state))
       
       ((unless (mcp-http-success-p status))
        (mv (concatenate 'string "MCP HTTP status " 
                        (coerce (explode-nonnegative-integer status 10 nil) 'string)
                        ": " body) 
            "" state))
       
       (result (parse-mcp-response body)))
    
    (mv (if (mcp-result->has-error result)
            (mcp-result->error result)
          nil)
        (mcp-result->content result)
        state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Main API: mcp-connect
;;
;; Creates an MCP connection with:
;;   1. MCP 2.x HTTP endpoint (stateless per-request protocol)
;;   2. Persistent ACL2 session (for fast code execution)
;;
;; The agent just gets an opaque connection object.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun find-id-terminator (s i)
  "Find the first whitespace character at or after index i, or (length s)."
  (declare (xargs :mode :program
                  :guard (and (stringp s) (natp i))
                  :measure (nfix (- (length s) i))))
  (if (or (>= i (length s)))
      (length s)
    (let ((c (char s i)))
      (if (or (eql c #\Space)
              (eql c #\Tab)
              (eql c #\Newline)
              (eql c #\Return))
          i
        (find-id-terminator s (1+ i))))))

(defun extract-session-id-from-response (response)
  "Extract the session ID token after 'ID: ' in a start_session response."
  (declare (xargs :mode :program :guard (stringp response)))
  (let ((pos (search "ID: " response)))
    (if (not pos)
        ""
      (let* ((start (+ pos 4))
             (end (find-id-terminator response start)))
        (if (and (<= start (length response))
                 (<= end (length response)))
            (subseq response start end)
          "")))))

(defun mcp-connect (endpoint state)
  "Connect to an MCP 2.x server and start an ACL2 session.
   Returns (mv err connection state) where connection is mcp-connection-p."
  (declare (xargs :guard (stringp endpoint)
                  :stobjs state
                  :mode :program))
  (b* (;; Start a persistent ACL2 session with a stateless MCP 2.x request.
       ((mv acl2-err acl2-response state)
        (mcp-call-tool-raw endpoint "start_session"
                           (list (cons "name" "mcp-client-session"))
                           state))
       ((when acl2-err)
        (mv (str::cat "MCP start_session error: " acl2-err) nil state))
       ;; Parse ACL2 session ID from response without assuming UUID width.
       (acl2-session-id
        (extract-session-id-from-response acl2-response))
       ;; Build connection object
       (conn (make-mcp-connection
              :endpoint endpoint
              :acl2-session-id acl2-session-id)))
    
    (mv nil conn state)))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Main API: Tool Calling
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun mcp-call-tool (conn tool-name args state)
  "Call an MCP tool. Returns (mv err content state)."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp tool-name)
                              (alistp args))
                  :stobjs state
                  :mode :program))
  (mcp-call-tool-raw (mcp-connection->endpoint conn)
                     tool-name
                     args
                     state))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; ACL2-MCP Convenience Functions
;;
;; These automatically use the persistent ACL2 session for fast execution.
;; The session ID is internal - agent code just passes the connection.
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun mcp-acl2-evaluate (conn code state)
  "Evaluate ACL2 code. Uses persistent session if available."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp code))
                  :stobjs state
                  :mode :program))
  (let* ((session-id (mcp-connection->acl2-session-id conn))
         (args (if (equal session-id "")
                   (list (cons "code" code))
                 (list (cons "code" code)
                       (cons "session_id" session-id)))))
    (mcp-call-tool conn "evaluate" args state)))

(defun mcp-acl2-admit (conn code state)
  "Test if ACL2 event would be admitted. Uses persistent session if available."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp code))
                  :stobjs state
                  :mode :program))
  (let* ((session-id (mcp-connection->acl2-session-id conn))
         (args (if (equal session-id "")
                   (list (cons "code" code))
                 (list (cons "code" code)
                       (cons "session_id" session-id)))))
    (mcp-call-tool conn "admit" args state)))

(defun mcp-acl2-prove (conn code state)
  "Prove ACL2 theorem. Uses persistent session if available."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp code))
                  :stobjs state
                  :mode :program))
  (let* ((session-id (mcp-connection->acl2-session-id conn))
         (args (if (equal session-id "")
                   (list (cons "code" code))
                 (list (cons "code" code)
                       (cons "session_id" session-id)))))
    (mcp-call-tool conn "prove" args state)))

(defun mcp-acl2-check-syntax (conn code state)
  "Check ACL2 code for syntax errors. Returns (mv err result state).
   err is non-nil if there are syntax errors."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp code))
                  :stobjs state
                  :mode :program))
  ;; Pass the session when available: the new server checks the code in that
  ;; session's world and rolls back any events it adds.
  (let* ((session-id (mcp-connection->acl2-session-id conn))
         (args (if (equal session-id "")
                   (list (cons "code" code))
                 (list (cons "code" code)
                       (cons "session_id" session-id)))))
    (mcp-call-tool conn "check_syntax" args state)))

(defun mcp-acl2-execute (conn code state)
  "Execute ACL2 code block via MCP. Handles multiple forms automatically.
   This is the main entry point for code execution - sends code to evaluate
   which handles multiple forms.
   Returns (mv err result state)."
  (declare (xargs :guard (and (mcp-connection-p conn)
                              (stringp code))
                  :stobjs state
                  :mode :program))
  ;; Just evaluate directly - the check_syntax tool is unreliable because
  ;; ACL2 doesn't have a true syntax-only checker. It runs the code with a
  ;; short timeout, which causes false positives on valid code that takes
  ;; more than 5 seconds to execute.
  (mcp-acl2-evaluate conn code state))

;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;
;; Connection Management
;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;;

(defun mcp-disconnect (conn state)
  "Clean up MCP connection, ending ACL2 session if active."
  (declare (xargs :guard (mcp-connection-p conn)
                  :stobjs state
                  :mode :program))
  (let ((session-id (mcp-connection->acl2-session-id conn)))
    (if (equal session-id "")
        (mv nil "No ACL2 session to end" state)
      (mcp-call-tool conn "end_session"
                     (list (cons "session_id" session-id))
                     state))))


; Chat - Interactive Chat Interface
; ==================================
; Load this file, then use (chat-setup) and (chat "your message").
;
; Usage:
;   cd src
;   acl2
;   (ld "chat.lisp")
;   (chat-setup) ; discover the local model and connect to ACL2-MCP
;   (chat "Hello!")
;   (chat "Can you compute factorial of 5?")
;   (chat-reset)  ; to start a fresh conversation

(in-package "ACL2")

(include-book "chat-lib"
              :ttags ((:quicklisp) (:quicklisp.osicat) (:quicklisp.dexador) 
                      (:http-json) (:llm-client) (:mcp-client) (:chat-loop)))

;; Loading performs no network I/O; run (chat-setup) before using (chat ...)

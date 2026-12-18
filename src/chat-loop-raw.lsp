(in-package "ACL2")

(declaim (notinline provider-response-for-loop execute-acl2-code-simple
                    read-user-input-for-loop close-mcp-for-loop))

(defun provider-response-for-loop (provider-config messages state)
  (llm-chat-completion-with-provider-and-usage provider-config messages state))

(defun execute-acl2-code-simple (code mcp-conn state)
  (if (not (mcp-connection-p mcp-conn))
      (mv "No MCP connection" "" state)
    (mcp-acl2-execute mcp-conn code state)))

(defun read-user-input-for-loop (state)
  (read-line-from-user state))

(defun close-mcp-for-loop (mcp-conn state)
  (close-mcp-connection-if-present mcp-conn state))
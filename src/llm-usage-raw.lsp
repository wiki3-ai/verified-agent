(in-package "ACL2")

(declaim (notinline parse-chat-usage))

(defun parse-chat-usage (json)
  (multiple-value-bind (err parsed)
      (parse-string-as-json json)
    (unless err
      (let* ((usage (and (consp parsed) (eq (car parsed) :object)
                         (assoc "usage" (cadr parsed) :test #'equal)))
             (total (and (consp usage) (consp (cdr usage))
                         (eq (cadr usage) :object)
                         (assoc "total_tokens" (caddr usage) :test #'equal))))
        (and total (natp (cdr total)) (cdr total))))))
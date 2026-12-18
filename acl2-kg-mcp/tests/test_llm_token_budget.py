"""Exercise the ACL2 chat loop against a local OpenAI-compatible provider."""

import json
import os
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
import subprocess
import threading

import pytest


ROOT = Path(__file__).resolve().parents[2]
ACL2 = os.environ.get("ACL2", "/home/acl2/saved_acl2")


@pytest.mark.parametrize(
    ("content", "usage", "expected"),
    [
        ("hello", {"total_tokens": 25}, "BUDGET=475 DONE=T ERROR=NIL"),
        ("hello", None, "BUDGET=498 DONE=T ERROR=NIL"),
        ("hello", "invalid", "BUDGET=498 DONE=T ERROR=NIL"),
        ("hello", {"total_tokens": -1}, "BUDGET=498 DONE=T ERROR=NIL"),
        ("hello", {"total_tokens": 0}, "BUDGET=500 DONE=T ERROR=NIL"),
        ("```acl2\n(+ 1 2)\n```", {"total_tokens": 500},
         "BUDGET=0 DONE=NIL ERROR=T"),
        ("hello", {"total_tokens": 500}, "BUDGET=0 DONE=T ERROR=NIL"),
    ],
)
def test_provider_usage_is_charged(content, usage, expected):
    if not Path(ACL2).is_file() or not (ROOT / "src/chat-lib.cert").is_file():
        pytest.skip("ACL2 and a certified chat-lib book are required")

    body = {"choices": [{"message": {"content": content}}]}
    if usage is not None:
        body["usage"] = usage
    payload = json.dumps(body).encode()

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            self.rfile.read(int(self.headers["Content-Length"]))
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, format, *args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        port = server.server_address[1]
        forms = f'''(include-book "{ROOT}/src/chat-lib" :ttags :all)
(defun test-token-budget (state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (agent state)
    (react-loop-with-provider
     (make-agent-state :token-budget 500 :time-budget 100 :max-steps 3
                       :execute-allowed t :max-context-tokens 8000)
     (make-custom-provider-config "http://127.0.0.1:{port}/" "test" "test")
     nil 3 state)
    (prog2$ (cw "BUDGET=~x0 DONE=~x1 ERROR=~x2~%"
                (agent-state->token-budget agent)
                (agent-state->done agent) (has-error-p agent))
            (mv nil state))))
(test-token-budget state)
:q
'''
        env = {**os.environ, "ACL2_SYSTEM_BOOKS": os.environ.get(
            "ACL2_SYSTEM_BOOKS", "/home/acl2/books")}
        result = subprocess.run(
            [ACL2], input=forms, text=True, capture_output=True,
            timeout=30, env=env, cwd=ROOT,
        )
        assert result.returncode == 0, result.stderr
        assert expected in result.stdout, result.stdout
        if content.startswith("```"):
            assert "[Executing:" not in result.stdout
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)


@pytest.mark.parametrize("execute_allowed", [True, False])
def test_tool_dispatch_obeys_permission(execute_allowed):
    if not Path(ACL2).is_file() or not (ROOT / "src/chat-lib.cert").is_file():
        pytest.skip("ACL2 and a certified chat-lib book are required")

    calls = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            request = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
            calls.append((self.path, request))
            if self.path == "/mcp":
                body = {"jsonrpc": "2.0", "id": request["id"],
                        "result": {"content": [{"type": "text", "text": "3"}]}}
            else:
                provider_calls = sum(path == "/provider" for path, _ in calls)
                content = "```acl2\n(+ 1 2)\n```" if provider_calls == 1 else "done"
                body = {"choices": [{"message": {"content": content}}],
                        "usage": {"total_tokens": 25}}
            payload = json.dumps(body).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, format, *args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        port = server.server_address[1]
        allowed = "t" if execute_allowed else "nil"
        forms = f'''(include-book "{ROOT}/src/chat-lib" :ttags :all)
(defun test-tool-dispatch (state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (agent state)
    (react-loop-with-provider
     (make-agent-state :token-budget 500 :time-budget 100 :max-steps 3
                       :execute-allowed {allowed} :max-context-tokens 8000)
     (make-custom-provider-config "http://127.0.0.1:{port}/provider" "test" "test")
     (make-mcp-connection :endpoint "http://127.0.0.1:{port}/mcp") 3 state)
    (prog2$ (cw "BUDGET=~x0 DONE=~x1 ERROR=~x2~%"
                (agent-state->token-budget agent)
                (agent-state->done agent) (has-error-p agent))
            (mv nil state))))
(test-tool-dispatch state)
:q
'''
        env = {**os.environ, "ACL2_SYSTEM_BOOKS": os.environ.get(
            "ACL2_SYSTEM_BOOKS", "/home/acl2/books")}
        result = subprocess.run([ACL2], input=forms, text=True, capture_output=True,
                                timeout=30, env=env, cwd=ROOT)
        assert result.returncode == 0, result.stderr
        tool_calls = [request for path, request in calls if path == "/mcp"]
        if execute_allowed:
            assert "BUDGET=250 DONE=T ERROR=NIL" in result.stdout, result.stdout
            assert len(tool_calls) == 1
            assert tool_calls[0]["params"]["name"] == "evaluate"
        else:
            assert "BUDGET=475 DONE=NIL ERROR=T" in result.stdout, result.stdout
            assert not tool_calls
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)


@pytest.mark.parametrize(("turns", "user_input", "expected"), [
    (0, "", "Session turn limit reached."),
    (1, "/exit\n", "Goodbye!"),
])
def test_interactive_session_fuel_and_exit(turns, user_input, expected):
    if not Path(ACL2).is_file() or not (ROOT / "src/chat-lib.cert").is_file():
        pytest.skip("ACL2 and a certified chat-lib book are required")

    forms = f'''(include-book "{ROOT}/src/chat-lib" :ttags :all)
(defun test-chat-session (state)
  (declare (xargs :mode :program :stobjs state))
  (interactive-chat-loop-with-provider-fueled
   *initial-chat-state* (make-local-provider-config "test") nil {turns} state))
(test-chat-session state)
{user_input}:q
'''
    env = {**os.environ, "ACL2_SYSTEM_BOOKS": os.environ.get(
        "ACL2_SYSTEM_BOOKS", "/home/acl2/books")}
    result = subprocess.run([ACL2], input=forms, text=True, capture_output=True,
                            timeout=30, env=env, cwd=ROOT)
    assert result.returncode == 0, result.stderr
    assert expected in result.stdout, result.stdout


def test_interactive_session_processes_one_turn():
    if not Path(ACL2).is_file() or not (ROOT / "src/chat-lib.cert").is_file():
        pytest.skip("ACL2 and a certified chat-lib book are required")

    calls = []

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            calls.append(json.loads(self.rfile.read(int(self.headers["Content-Length"]))))
            payload = json.dumps({"choices": [{"message": {"content": "done"}}],
                                  "usage": {"total_tokens": 25}}).encode()
            self.send_response(200)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(payload)))
            self.end_headers()
            self.wfile.write(payload)

        def log_message(self, format, *args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        port = server.server_address[1]
        forms = f'''(include-book "{ROOT}/src/chat-lib" :ttags :all)
(defun test-one-chat-turn (state)
  (declare (xargs :mode :program :stobjs state))
  (mv-let (agent state)
    (interactive-chat-loop-with-provider-fueled
     (make-agent-state :token-budget 500 :time-budget 100 :max-steps 3
                       :max-context-tokens 8000)
     (make-custom-provider-config "http://127.0.0.1:{port}/" "test" "test")
     nil 1 state)
    (prog2$ (cw "BUDGET=~x0 DONE=~x1~%"
                (agent-state->token-budget agent) (agent-state->done agent))
            (mv nil state))))
(test-one-chat-turn state)
hello
:q
'''
        env = {**os.environ, "ACL2_SYSTEM_BOOKS": os.environ.get(
            "ACL2_SYSTEM_BOOKS", "/home/acl2/books")}
        result = subprocess.run([ACL2], input=forms, text=True, capture_output=True,
                                timeout=30, env=env, cwd=ROOT)
        assert result.returncode == 0, result.stderr
        assert "Session turn limit reached." in result.stdout, result.stdout
        assert "BUDGET=475 DONE=T" in result.stdout, result.stdout
        assert len(calls) == 1
        assert any(message["content"] == "hello" for message in calls[0]["messages"])
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)
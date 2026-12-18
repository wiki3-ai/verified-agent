"""Unit tests for Lisp comment extraction (no Weaviate required)."""

from acl2_kg_mcp.weaviate_client import extract_lisp_comments


def test_extracts_semicolon_comments() -> None:
    code = ";; Header comment\n(defun foo (x)\n  ; inner note\n  (+ x 1))\n"
    assert extract_lisp_comments(code) == "Header comment\ninner note"


def test_ignores_semicolons_in_strings_and_escaped_symbols() -> None:
    code = (
        '(defun foo () (list "not ; a comment" \'|also ; not| #\\;))\n'
        ";; real comment\n"
    )
    assert extract_lisp_comments(code) == "real comment"


def test_extracts_nested_block_comments() -> None:
    code = "(defun foo () #| outer #| inner |# still outer |# 1)\n"
    assert "outer" in extract_lisp_comments(code)
    assert "inner" in extract_lisp_comments(code)


def test_empty_input() -> None:
    assert extract_lisp_comments("") == ""
    assert extract_lisp_comments("(defun foo () 1)") == ""

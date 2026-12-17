"""Smoke tests for the standalone knowledge graph browser."""

import importlib.util
from pathlib import Path
import sys
from types import SimpleNamespace


spec = importlib.util.spec_from_file_location(
    "kg_browser", Path(__file__).resolve().parents[2] / "utils" / "kg_browser.py"
)
browser = importlib.util.module_from_spec(spec)
sys.modules[spec.name] = browser
spec.loader.exec_module(browser)


def test_index_renders_with_knowledge_graph(monkeypatch):
    response = SimpleNamespace(total_count=12, groups=[])
    collection = SimpleNamespace(
        aggregate=SimpleNamespace(over_all=lambda **kwargs: response)
    )
    client = SimpleNamespace(
        collections=SimpleNamespace(get=lambda name: collection)
    )
    monkeypatch.setattr(browser, "_get_client", lambda: client)
    monkeypatch.setattr(browser, "_get_available_versions", lambda client: [])

    result = browser.app.test_client().get("/")

    assert result.status_code == 200
    assert b"12" in result.data


def test_templates_compile():
    for template in browser.app.jinja_env.list_templates():
        browser.app.jinja_env.get_template(template)
    assert "search_results.html" in browser.app.jinja_env.list_templates()


def test_empty_search_redirects_to_index():
    result = browser.app.test_client().get("/search")

    assert result.status_code == 302
    assert result.headers["Location"].endswith("/")
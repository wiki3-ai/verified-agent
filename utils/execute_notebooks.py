#!/usr/bin/env python3
"""Execute generated Lisp notebooks in place with nbclient."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path

import nbformat
from nbclient import NotebookClient


def execute_notebook(path: Path, timeout: int, allow_errors: bool) -> None:
    print(f"Executing {path} ...", flush=True)
    nb = nbformat.read(path, as_version=4)

    # Clear stale outputs/execution counts before re-running.
    for cell in nb.cells:
        if cell.get("cell_type") == "code":
            cell["outputs"] = []
            cell["execution_count"] = None

    kernel_name = nb.metadata.get("kernelspec", {}).get("name")
    client = NotebookClient(
        nb,
        timeout=timeout,
        kernel_name=kernel_name,
        allow_errors=allow_errors,
        resources={"metadata": {"path": str(path.parent.resolve())}},
    )
    client.execute()
    nbformat.write(nb, path)
    print(f"Executed {path}", flush=True)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("notebooks", nargs="+", type=Path)
    parser.add_argument(
        "--timeout",
        type=int,
        default=600,
        help="Per-cell execution timeout in seconds (default: 600)",
    )
    parser.add_argument(
        "--allow-errors",
        action="store_true",
        help="Continue and save output when a cell errors",
    )
    args = parser.parse_args(argv)

    failures: list[Path] = []
    for notebook in args.notebooks:
        try:
            execute_notebook(notebook, args.timeout, args.allow_errors)
        except Exception as exc:  # report all notebooks before failing the make target
            failures.append(notebook)
            print(f"ERROR executing {notebook}: {exc}", file=sys.stderr, flush=True)

    if failures:
        print(
            "Failed notebooks: " + ", ".join(str(path) for path in failures),
            file=sys.stderr,
        )
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

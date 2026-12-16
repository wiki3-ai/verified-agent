#!/bin/bash
# Post-create setup script for the ACL2 Verified Agent devcontainer

set -e

WORKSPACE_FOLDER="${1:-/workspaces/verified-agent}"
VENV="${WORKSPACE_FOLDER}/.venv"

echo "=== Setting up ACL2 Verified Agent devcontainer ==="

# --- Rust toolchain ---
# The acl2-mcp package build compiles the vendored parinfer-rust library, so
# Rust has to be available before `pip install`.
echo ""
echo "Setting up Rust toolchain..."
if [ ! -f "$HOME/.cargo/env" ]; then
    echo "Installing Rust..."
    curl https://sh.rustup.rs -sSf | sh -s -- -y
    echo "✓ Rust installed"
else
    echo "✓ Rust already installed"
fi

# Source cargo environment for this script
. "$HOME/.cargo/env"

# --- Python virtual environment + acl2-mcp ---
echo ""
echo "Setting up Python virtual environment..."
if [ ! -d "${VENV}" ]; then
    python3 -m venv "${VENV}"
    echo "✓ Python venv created"
fi
"${VENV}/bin/pip" install --upgrade pip
# acl2-mcp bundles the ACL2 Jupyter kernel sources and builds
# libparinfer_rust during install; dev extras provide pytest/mypy.
"${VENV}/bin/pip" install -e "${WORKSPACE_FOLDER}/acl2-mcp[dev]"
echo "✓ acl2-mcp installed"

# --- ACL2 Knowledge Graph MCP server ---
# Vendored from wiki3-ai/acl2-kg-mcp and ported to the MCP 2.x Server API,
# so it shares the main venv with acl2-mcp. It queries a Weaviate instance on
# the host; see README.md for the data volume and Ollama requirements.
echo ""
echo "Setting up ACL2 KG MCP..."
"${VENV}/bin/pip" install -e "${WORKSPACE_FOLDER}/acl2-kg-mcp[dev]" langchain-ollama
echo "✓ acl2-kg-mcp installed"

# --- parinfer-rust CLI ---
# The ACL2-side parinfer-fixer.lisp shells out to the parinfer-rust executable.
echo ""
echo "Setting up parinfer-rust CLI..."
if command -v parinfer-rust >/dev/null 2>&1; then
    echo "✓ parinfer-rust already installed"
else
    echo "Installing parinfer-rust from GitHub..."
    cargo install --git https://github.com/eraserhd/parinfer-rust
    echo "✓ parinfer-rust installed"
fi

# --- ACL2 Jupyter kernelspec for acl2-mcp ---
# The MCP server drives ACL2 through the ACL2 Jupyter kernel. Provision the
# kernelspec (and confirm the bundled parinfer library is present) once.
echo ""
echo "Provisioning ACL2 MCP kernelspec..."
export ACL2="${ACL2:-/home/acl2/saved_acl2}"
export ACL2_HOME="${ACL2_HOME:-/home/acl2}"
export ACL2_SYSTEM_BOOKS="${ACL2_SYSTEM_BOOKS:-/home/acl2/books}"
export ACL2_CUSTOMIZATION="${ACL2_CUSTOMIZATION:-NONE}"
if [ -x "${ACL2}" ] && [ -d "${ACL2_SYSTEM_BOOKS}" ]; then
    "${VENV}/bin/acl2-mcp-install" || \
        echo "Warning: acl2-mcp-install failed; the server will retry on first use"
else
    echo "Warning: ACL2 not found at ${ACL2}; skipping kernelspec provisioning"
fi

# --- ACL2 VS Code language + notebook renderer extension ---
# The image places the extension at /opt/acl2/vscode-extensions/acl2-language;
# VS Code discovers it when it is linked into the remote extensions folder.
# This is the same setup upstream's acl2-jupyter devcontainer performs in its
# postCreateCommand, which our script replaces.
if [ -d /opt/acl2/vscode-extensions/acl2-language ]; then
    echo ""
    echo "Linking ACL2 VS Code extension..."
    EXTENSIONS_DIR="${HOME}/.vscode-server/extensions"
    mkdir -p "${EXTENSIONS_DIR}"
    ln -sfn /opt/acl2/vscode-extensions/acl2-language \
        "${EXTENSIONS_DIR}/acl2-jupyter.acl2-language-0.1.0" || true
    echo "✓ ACL2 extension linked"
fi

# --- Add cargo to bashrc if not present ---
if ! grep -q 'source.*\.cargo/env' ~/.bashrc 2>/dev/null; then
    echo '' >> ~/.bashrc
    echo '# Rust/Cargo environment' >> ~/.bashrc
    echo '[ -f "$HOME/.cargo/env" ] && source "$HOME/.cargo/env"' >> ~/.bashrc
    echo "✓ Added cargo to ~/.bashrc"
fi

echo ""
echo "=== Setup complete! ==="
echo "  - Python venv: ${WORKSPACE_FOLDER}/.venv"
echo "  - Rust: ~/.cargo"
echo "  - parinfer-rust: $(command -v parinfer-rust || echo 'will be available in new shell')"

#!/bin/bash
# Start the HTTP MCP endpoint used by the ACL2-side mcp-client book (port 8000).
#
# VS Code launches acl2-mcp itself over stdio (see the mcp.servers entry in
# devcontainer.json); this background mcp-proxy exposes the same server over
# Streamable HTTP so ACL2 code can call it at http://localhost:8000/mcp.
# Safe to run repeatedly: it does nothing if the endpoint is already up.

set -e

WORKSPACE_FOLDER="${1:-/workspaces/verified-agent}"
VENV="${WORKSPACE_FOLDER}/.venv"
PROXY_VENV="${WORKSPACE_FOLDER}/.venv-mcp-proxy"
PORT="${ACL2_MCP_PROXY_PORT:-8000}"
LOG="${ACL2_MCP_PROXY_LOG:-/tmp/acl2-mcp-proxy.log}"

if [ ! -x "${PROXY_VENV}/bin/mcp-proxy" ] || [ ! -x "${VENV}/bin/acl2-mcp" ]; then
    echo "ACL2 MCP HTTP endpoint skipped: mcp-proxy or acl2-mcp is not installed"
    exit 0
fi

# Already listening (e.g. started by a previous container start)?
if (exec 3<>/dev/tcp/127.0.0.1/"${PORT}") 2>/dev/null; then
    exec 3>&-
    echo "ACL2 MCP HTTP endpoint already listening on port ${PORT}"
    exit 0
fi

# mcp-proxy launches `acl2-mcp` from PATH; point it at the project venv.
export PATH="${VENV}/bin:${PATH}"
nohup "${PROXY_VENV}/bin/mcp-proxy" acl2-mcp \
    --transport streamablehttp --port "${PORT}" --pass-environment \
    >"${LOG}" 2>&1 &
echo "Started ACL2 MCP HTTP endpoint on http://localhost:${PORT}/mcp (log: ${LOG})"

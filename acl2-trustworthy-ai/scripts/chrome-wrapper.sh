#!/usr/bin/env bash
# Chrome wrapper for Marp PDF/PPTX export inside containers.
# Adds flags required when running as non-root in Docker (no user namespaces,
# small /dev/shm). Marp CLI has no flag for these, so we wrap the binary.
set -euo pipefail

CHROME="${CHROME_BIN:-$HOME/.cache/ms-playwright/chromium-1255/chrome-linux-arm64/chrome}"

exec "$CHROME" \
  --no-sandbox \
  --disable-setuid-sandbox \
  --disable-dev-shm-usage \
  --disable-gpu \
  "$@"

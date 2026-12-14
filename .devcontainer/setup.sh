#!/usr/bin/env bash
# Runs once when the codespace is created: install Lean and build the engine.
set -euo pipefail
if ! command -v lake >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/lake" ]; then
  curl -sSfL https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
export PATH="$HOME/.elan/bin:$PATH"
lake build soon-engine
echo "Engine built."

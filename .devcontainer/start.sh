#!/usr/bin/env bash
# Runs each time you open the codespace: start the game and keep it in this terminal.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lake build soon-engine
cd server
echo
echo "S👀N lite is starting on port 8787. Open the Ports tab for its address."
echo "Speed x${SOON_SPEED:-360}: a 48-hour market lasts about 8 minutes. Stop with Ctrl+C."
echo
SOON_SPEED="${SOON_SPEED:-360}" SOON_DATA="../.soon-data" exec node --experimental-strip-types src/main.ts

#!/usr/bin/env bash
# Runs each time you open the codespace: start the game and keep it in this terminal.
set -euo pipefail
export PATH="$HOME/.elan/bin:$PATH"
lake build soon-perp
# An admin key for this run, unless one is set. Open the game with #admin at the end of its address to use it.
if [ -z "${SOON_ADMIN:-}" ]; then SOON_ADMIN="$(head -c 12 /dev/urandom | od -An -tx1 | tr -d ' \n')"; fi
export SOON_ADMIN
cd server
echo
echo "S👀N is starting on port 8787. Open the Ports tab for its address."
echo "Real time (speed x${SOON_SPEED:-1}). For a quick demo, stop with Ctrl+C and run: SOON_SPEED=600 bash .devcontainer/start.sh (a day lasts 2.4 minutes)"
echo "Moderator key for this run: $SOON_ADMIN   (add #admin to the game's address to list posts and rule on them)"
echo
SOON_SPEED="${SOON_SPEED:-1}" SOON_DATA="../.soon-data" exec node --experimental-strip-types src/main.ts

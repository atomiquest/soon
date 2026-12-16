#!/bin/sh
# Replays one saved game through two builds of the soon-perp binary and says whether they end up the same.
# For checking a change of rules against the real saved game before it is deployed: the server rebuilds the
# game at every start by replaying its saved events, and stops if any is answered differently.
#
# Usage: scripts/replay-check.sh <events.jsonl> <binary-a> <binary-b>     (from the repository root)
# Prints `same` with what was compared, or `different` with the first difference, and exits 0 or 1.
#
# It replays the way the server does (PerpGame.open), then compares, for each binary: the engine's whole state
# and the public page data, at the last saved moment and again after one tick at the present moment (the same
# moment for both). That covers the season, every market's price, mark, net position and outcome, and every
# player's wallet and worth.
#
# A saved game holds every player's sign-in token. This script works on copies in a temporary folder that it
# deletes, never prints an event line, and writes nothing next to the saved game or into the repository.
set -eu
if [ $# -ne 3 ]; then echo "usage: scripts/replay-check.sh <events.jsonl> <binary-a> <binary-b>" >&2; exit 2; fi
for f in "$1" "$2" "$3"; do [ -f "$f" ] || { echo "no such file: $f" >&2; exit 2; }; done

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
mkdir "$tmp/a" "$tmp/b"
cp "$1" "$tmp/a/events.jsonl"
cp "$1" "$tmp/b/events.jsonl"
wall=$(date +%s)

# No store, no moderator key, no judge: nothing is fetched and nothing is written back anywhere.
unset SOON_STORE_REPO SOON_STORE_TOKEN SOON_ADMIN SOON_JUDGE_KEY RENDER_GIT_COMMIT 2>/dev/null || true

printf 'first binary:  '
node server/scripts/replay-state.ts replay "$tmp/a" "$2" "$wall" "$tmp/a.json"
printf 'second binary: '
node server/scripts/replay-state.ts replay "$tmp/b" "$3" "$wall" "$tmp/b.json"
node server/scripts/replay-state.ts compare "$tmp/a.json" "$tmp/b.json"

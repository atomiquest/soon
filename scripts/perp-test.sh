#!/bin/sh
# Runs the scripted game in tests/perp/ through the soon-perp binary and compares every reply.
# Usage: scripts/perp-test.sh   (from the repository root)
set -eu
lake build soon-perp >/dev/null
out=$(mktemp)
.lake/build/bin/soon-perp < tests/perp/session.in > "$out"
if grep -q '"conserved":false' "$out"; then echo "FAIL: a reply reports conserved=false"; exit 1; fi
# Each account's mark is rounded by itself, so a table may be a few millionths off its balance sheet. More is a bug.
if grep -o '"drift":-\{0,1\}[0-9]*' "$out" | grep -qE '"drift":-?[0-9]{3,}$'; then echo "FAIL: a table reports drift of 100 millionths or more"; exit 1; fi
if diff -u tests/perp/session.expected "$out"; then
  echo "ok   $(wc -l < "$out" | tr -d ' ') replies match tests/perp/session.expected"
else
  echo "FAIL: replies differ from tests/perp/session.expected"; exit 1
fi

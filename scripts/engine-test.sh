#!/bin/sh
# Runs the scripted game in tests/engine/ through the soon-engine binary and compares every reply.
# Usage: scripts/engine-test.sh   (from the repository root)
set -eu
lake build soon-engine >/dev/null
out=$(mktemp)
.lake/build/bin/soon-engine < tests/engine/session.in > "$out"
if grep -q '"conserved":false' "$out"; then echo "FAIL: a reply reports conserved=false"; exit 1; fi
if grep -o '"drift":-\{0,1\}[0-9]*' "$out" | grep -qv '"drift":0$'; then echo "FAIL: a table reports nonzero drift"; exit 1; fi
if diff -u tests/engine/session.expected "$out"; then
  echo "ok   $(wc -l < "$out" | tr -d ' ') replies match tests/engine/session.expected"
else
  echo "FAIL: replies differ from tests/engine/session.expected"; exit 1
fi

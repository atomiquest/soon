#!/bin/sh
# Runs the scripted game in tests/perp/ through the soon-perp binary and compares every reply.
# Usage: scripts/perp-test.sh   (from the repository root)
set -eu
lake build soon-perp >/dev/null
fail=0
for name in session court floor found-fade-after-liquidation ruling-liquidates-first; do
  out=$(mktemp)
  .lake/build/bin/soon-perp < "tests/perp/$name.in" > "$out"
  if grep -q '"conserved":false' "$out"; then echo "FAIL: $name: a reply reports conserved=false"; fail=1; fi
  if grep -q '"balanced":false' "$out"; then echo "FAIL: $name: a reply reports balanced=false (the court does not hold exactly the open bonds)"; fail=1; fi
  # Each account's mark is rounded by itself, so a table may be a few millionths off its balance sheet. More is a bug.
  if grep -o '"drift":-\{0,1\}[0-9]*' "$out" | grep -qE '"drift":-?[0-9]{3,}$'; then echo "FAIL: $name: a table reports drift of 100 millionths or more"; fail=1; fi
  if diff -u "tests/perp/$name.expected" "$out"; then
    echo "ok   $(wc -l < "$out" | tr -d ' ') replies match tests/perp/$name.expected"
  else
    echo "FAIL: replies differ from tests/perp/$name.expected"; fail=1
  fi
done
exit $fail

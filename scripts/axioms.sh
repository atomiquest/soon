#!/bin/sh
# Prints the axioms of every theorem named in the tables of PROOFS.md, and fails if any of them rests on
# anything other than propext, Classical.choice and Quot.sound, or is not found.
# The names are read from PROOFS.md itself (first column: the theorems; second column: the file), so the page
# and this check cannot drift apart.
# Usage: scripts/axioms.sh   (from the repository root; it builds the Soon library first)
set -eu
lake build Soon >/dev/null
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

awk -F'|' '
  $3 ~ /`Soon\/[A-Za-z]+\.lean`/ {
    file = $3; gsub(/[` ]/, "", file)
    if (file == "Soon/Engine.lean") ns = "Soon"
    else if (file == "Soon/Table.lean") ns = "Soon.Table"
    else if (file == "Soon/Rumor.lean" || file == "Soon/RumorProofs.lean") ns = "Soon.Rumor"
    else if (file == "Soon/RumorGame.lean" || file == "Soon/RumorGameProofs.lean") ns = "Soon.RumorGame"
    else if (file == "Soon/Court.lean") ns = "Soon.Court"
    else if (file == "Soon/Tick.lean") ns = "Soon.Tick"
    else { print "axioms.sh: no namespace known for " file > "/dev/stderr"; exit 1 }
    n = split($2, parts, "`")
    for (i = 2; i <= n; i += 2) print ns "." parts[i]
  }' PROOFS.md | sort -u > "$tmp/names"

count=$(wc -l < "$tmp/names" | tr -d ' ')
if [ "$count" -eq 0 ]; then echo "FAIL: no theorem names found in PROOFS.md"; exit 1; fi

{ echo "import Soon"; sed 's/^/#print axioms /' "$tmp/names"; } > "$tmp/Axioms.lean"
if ! lake env lean "$tmp/Axioms.lean" > "$tmp/out" 2>&1; then
  cat "$tmp/out"
  echo "FAIL: Lean could not print the axioms (a name in PROOFS.md that does not exist?)"
  exit 1
fi

# One theorem per line, even where Lean wrapped a long list.
{ tr '\n' ' ' < "$tmp/out"; echo; } | sed "s/ '/\n'/g" | sed 's/  */ /g; s/ *$//' > "$tmp/lines"
cat "$tmp/lines"

bad=$(awk '
  /does not depend on any axioms/ { next }
  /depends on axioms: \[/ {
    list = $0; sub(/.*\[/, "", list); sub(/\].*/, "", list)
    n = split(list, ax, /, */)
    for (i = 1; i <= n; i++) if (ax[i] != "propext" && ax[i] != "Classical.choice" && ax[i] != "Quot.sound") { print; next }
    next
  }
  { print }' "$tmp/lines")
if [ -n "$bad" ]; then
  echo
  echo "FAIL: outside propext, Classical.choice, Quot.sound:"
  echo "$bad"
  exit 1
fi
got=$(wc -l < "$tmp/lines" | tr -d ' ')
if [ "$got" -ne "$count" ]; then echo "FAIL: PROOFS.md names $count theorems, Lean answered for $got"; exit 1; fi
echo
echo "ok   $count theorems named in PROOFS.md; none rests on anything but propext, Classical.choice, Quot.sound"

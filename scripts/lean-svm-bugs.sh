#!/bin/sh
# Builds the reproductions of docs/lean-svm-bugs.md with lean-svm and runs them in LiteSVM.
# For each: what Lean computes (#eval, printed by lake build), then what the compiled program leaves.
# Usage: scripts/lean-svm-bugs.sh   (from the repository root)
set -u
mkdir -p build
run() {  # run <module> <entrypoint> <words...>
  m=$1; e=$2; shift 2
  so="build/repro-$m-$e.so"; rm -f "$so"
  echo "--- Repro.$m.$e, instruction data: $*"
  if lake exe lean-svm build "Repro.$m" "Repro.$m.$e" -o "$so" > build/repro.log 2>&1 && [ -f "$so" ]; then
    cargo run --release -q --manifest-path tests/Cargo.toml --bin repro -- "$so" "$@"
  else
    grep -m1 "compile error" build/repro.log || cat build/repro.log
  fi
}
for m in Bug1 Bug2 Bug2Small Bug3; do
  echo "=== Repro/$m.lean: what Lean computes"
  touch "Repro/$m.lean"
  lake build "Repro.$m" 2>&1 | grep "^info:"
done
run Bug1 entrypoint 7 3
run Bug1 entryFixed 7 3
run Bug2 entrypoint 0 0 0
run Bug2 entryFixed 0 0 0
run Bug2Small entrypoint 1 2 3
run Bug2Small entryFixed 1 2 3
run Bug3 entrypoint 0 0 0
run Bug3 entryFixed 0 0 0

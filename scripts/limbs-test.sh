#!/bin/sh
# Compiles LimbsProgram.lean (the limb arithmetic of Soon/Limbs.lean) with lean-svm and runs it in LiteSVM
# against Rust's own 128-bit arithmetic.
# Usage: scripts/limbs-test.sh   (from the repository root)
set -eu
lake build LimbsProgram >/dev/null
mkdir -p build
lake exe lean-svm build LimbsProgram LimbsProgram.entrypoint -o build/limbs.so >/dev/null
echo "build/limbs.so: $(wc -c < build/limbs.so | tr -d ' ') bytes"
cargo run --release -q --manifest-path tests/Cargo.toml --bin limbs -- build/limbs.so

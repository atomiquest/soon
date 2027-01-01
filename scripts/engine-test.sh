#!/bin/sh
# Compiles EngineProgram.lean (the engine's on-chain state, issue #3) and Program.lean (the market it belongs to)
# with lean-svm, and runs both in LiteSVM: every instruction of the engine, and every refusal.
# Usage: scripts/engine-test.sh   (from the repository root)
set -eu
lake build EngineProgram Program >/dev/null
mkdir -p build
lake exe lean-svm build EngineProgram EngineProgram.entrypoint -o build/engine.so >/dev/null
lake exe lean-svm build Program Program.entrypoint -o build/soon.so >/dev/null
echo "build/engine.so: $(wc -c < build/engine.so | tr -d ' ') bytes"
cargo run --release -q --manifest-path tests/Cargo.toml --bin engine -- build/engine.so build/soon.so

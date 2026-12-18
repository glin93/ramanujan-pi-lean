#!/bin/sh
set -eu
cd "$(dirname "$0")"
# Limit module discovery to the compiled files, excluding toolchains and past builds.
mkdir -p .local/replay
for src in .local/Clausen.olean Checks/*.lean; do
  name=$(basename "$src" .lean)
  cp ".local/${name%.olean}.olean" .local/replay/
done
lake env sh -c 'LEAN_PATH="$PWD/.local/replay:$LEAN_PATH" leanchecker -v PackedProof CertBridge Ramanujan1103'

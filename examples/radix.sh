#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p .local/example
lake env sh -ec '
  lean -R Checks -o .local/example/Radix.olean Checks/Radix.lean
  LEAN_PATH="$PWD/.local/example:$LEAN_PATH" lean examples/Radix.lean
'

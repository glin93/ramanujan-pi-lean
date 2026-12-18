#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
if [ ! -f Checks/Ramanujan1103.lean ]; then
  echo "The paper graph needs v1.0.0. See research/trajectory/README.md for the worktree command." >&2
  exit 1
fi
mkdir -p .local/trajectory
lake env sh -ec '
  export LEAN_PATH="$PWD/.local/trajectory:$PWD/.local:$LEAN_PATH"
  lean -R research/trajectory -o .local/trajectory/Routes.olean research/trajectory/Routes.lean >.local/trajectory/axioms.txt
  diff -u research/trajectory/axioms.txt .local/trajectory/axioms.txt
  lean research/trajectory/TraceDeps.lean >.local/trajectory/deps.tsv
'
python3 research/trajectory/analyze.py --extract

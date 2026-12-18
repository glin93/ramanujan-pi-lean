#!/bin/sh
# Run after installing the toolchain and obtaining the pinned dependencies.
set -eu
cd "$(dirname "$0")/../.."
sh research/community/lint.sh
python3 research/community/preview_abel.py
lake env lean -DwarningAsError=true -DautoImplicit=false -DmaxSynthPendingDepth=3 \
  -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=true \
  .local/preview/AbelLimit.lean
sh check-bridge.sh
for file in examples/*.lean; do
  lake env lean -DwarningAsError=true "$file"
done
sh replay-final.sh

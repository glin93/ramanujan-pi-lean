#!/bin/sh
# Replay every library module from its imports, including optional proof routes.
set -eu
cd "$(dirname "$0")"
mkdir -p .local
lake build AuditFinal PolyCert QSeries RamanujanPi.Proof.AxisE4 RamanujanPi.Proof.Order29
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
lake env leanchecker -v PolyCert QSeries RamanujanPi AuditFinal >.local/replay-all.log
for f in PolyCert.lean QSeries.lean RamanujanPi.lean AuditFinal.lean \
         PolyCert/*.lean QSeries/*.lean RamanujanPi/*.lean RamanujanPi/Proof/*.lean; do
  mod=$(printf '%s' "${f%.lean}" | tr / .)
  grep -Fxq "replaying $mod" .local/replay-all.log || { echo "Missing $mod" >&2; exit 1; }
done
grep -c '^replaying ' .local/replay-all.log

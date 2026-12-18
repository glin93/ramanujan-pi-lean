#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p .local
lake build
lake build PolyCert QSeries RamanujanPi.Proof.AxisE4 RamanujanPi.Proof.Order29
lake env lean Audit.lean >.local/core-audit.txt
lake env lean AuditFinal.lean >.local/final-audit.txt
cat .local/final-audit.txt
for t in ramanujan_1103 ramanujan_1103_textbook audited_ramanujan_1103; do
  grep -Fqx "'$t' depends on axioms: [propext, Classical.choice, Quot.sound]" .local/final-audit.txt
done

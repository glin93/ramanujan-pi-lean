#!/bin/sh
set -eu
cd "$(dirname "$0")"
lake exe cache get $(awk '/^(public )?import Mathlib\./ {print $NF}' \
  PolyCert/*.lean QSeries/*.lean RamanujanPi/*.lean RamanujanPi/Proof/*.lean | sort -u)

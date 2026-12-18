#!/bin/sh
set -eu
lake exe cache get $(awk '/^import Mathlib\./ {print $2}' RamanujanPi.lean RamanujanPi/*.lean | sort -u)

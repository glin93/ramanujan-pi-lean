#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build PolyCert.Radix
lake env lean examples/Radix.lean

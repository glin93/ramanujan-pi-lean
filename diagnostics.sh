#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
for f in weber29 nome_series flux_series branch_certificate; do
  python3 "Checks/$f.py"
done

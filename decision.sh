#!/bin/sh
set -eu
cd "$(dirname "$0")"
printf '\n- **%s** %s\n' "$(date '+%Y-%m-%d %H:%M:%S %z')" "$*" >> DECISIONS.md

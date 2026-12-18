#!/bin/sh
set -eu
cd "$(dirname "$0")/../.."
lake build PolyCert QSeries
lake env sh -ec '
  for file in QSeries/*.lean PolyCert/*.lean; do
    echo "Checking $file"
    lean -DwarningAsError=true -DautoImplicit=false -Dpp.unicode.fun=true -DmaxSynthPendingDepth=3 \
      -Dweak.linter.mathlibStandardSet=true -Dweak.linter.style.header=true \
      -Dweak.linter.checkInitImports=true -Dweak.linter.style.longFile=1500 "$file"
  done
'
python3 - <<'PYTHON'
from pathlib import Path
for d in ('QSeries', 'PolyCert'):
    for p in Path(d).glob('*.lean'):
        lines = p.read_text().splitlines()
        imports = [s for s in lines if s.startswith('public import ')]
        if sorted(imports) != imports or any(len(s) > 100 for s in lines):
            raise SystemExit(f"Check import order and line length in {p}")
PYTHON

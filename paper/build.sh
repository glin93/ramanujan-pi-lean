#!/bin/sh
set -eu
cd "$(dirname "$0")"
python3 matrix.py
mkdir -p ../.local/arxiv
python3 - <<'PY'
from pathlib import Path
import zipfile
s = Path("main.tex").read_text()
marker = r"\csname @@input\endcsname matrix.tex "
assert s.count(marker) == 1
s = s.replace(marker,Path("matrix.tex").read_text().strip())
Path("../.local/arxiv/main.tex").write_text(s)
with zipfile.ZipFile("../.local/what-survives-arxiv.zip","w",zipfile.ZIP_DEFLATED) as z:
    z.writestr("main.tex",s)
PY
cd ../.local/arxiv
pdflatex -interaction=nonstopmode -halt-on-error main.tex >pass1.log
pdflatex -interaction=nonstopmode -halt-on-error main.tex >pass2.log
if grep -E 'LaTeX Warning:|Overfull|^!' main.log; then exit 1; fi
cp main.pdf ../../paper/what-survives.pdf

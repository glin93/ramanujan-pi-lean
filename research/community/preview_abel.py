"""Prepare a local, unsubmitted AbelLimit edit without modifying the upstream checkout."""
import difflib
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[2]
target = "Mathlib/Analysis/Complex/AbelLimit.lean"
source = Path(sys.argv[1]) if len(sys.argv) == 2 else root/".lake/packages/mathlib"/target
before = source.read_text()
body = (root/"QSeries/AbelMean.lean").read_text().split("open Filter Finset Topology\n\n")[1]
body = body.replace("public theorem Real.", "theorem ").replace("Real.tendsto_tsum", "tendsto_tsum")
if "tendsto_abelMean_of_tendsto" in before or not before.rstrip().endswith("end Real"):
    raise SystemExit("Upstream layout or declarations have changed. Inspect the target file.")
after = before.rstrip().removesuffix("end Real") + body + "\nend Real\n"
dst = root/".local"/"preview"
dst.mkdir(parents=True, exist_ok=True)
(dst/"AbelLimit.lean").write_text(after)
(dst/"AbelLimit.diff").write_text("".join(difflib.unified_diff(
    before.splitlines(True), after.splitlines(True), "a/"+target, "b/"+target)))

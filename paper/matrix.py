"""Regenerate the paper figure from the measured reachability labels."""
import csv
from pathlib import Path
p = Path(__file__).resolve().parent
columns = 'original direct control viaDisc viaAxis viaAxisProduct directFull viaFull viaOrder'.split()
with (p.parent/'research/trajectory/goals.csv').open() as f:
    rows = list(csv.DictReader(f))
assert all(r[c]=='1' for r in rows[:7] for c in columns)
assert [sum(int(r[c]) for r in rows) for c in columns]==[13,8,8,9,9,10,7,13,12]
with (p/'matrix.tex').open('w') as f:
    for r in rows[7:]:
        name = r['theorem'].split('.')[-1].removeprefix('of_')
        print(r'\id{'+name+'}&'+'&'.join(r'\yes' if r[c]=='1' else r'\noo' for c in columns)+r'\\',file=f)

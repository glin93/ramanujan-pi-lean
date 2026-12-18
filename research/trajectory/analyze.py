"""Run from the project root after TraceDeps.lean."""
from pathlib import Path
import csv, re, zipfile
out = Path(__file__).resolve().parent
def save(file, cols, rows):
    with (out / file).open('w', newline='',encoding='utf8') as f:
        w=csv.writer(f,lineterminator='\n')
        w.writerow(cols.split())
        w.writerows(rows)
def log(s):
    return re.findall(r'^- \*\*(.*?)\*\* (.*)$',s,re.M)
records=log(Path('DECISIONS.md').read_text())
print('records',len(records),records[0][0],records[-1][0])
archives=sorted(Path('snapshots').glob('*.zip'))
def read(z):
    with zipfile.ZipFile(z) as f:
        return {n:f.read(n) for n in f.namelist() if n.endswith('.lean')}, log(f.read('DECISIONS.md').decode()),f.read('Checks/audit.txt').decode()
final=read(archives[-1])[0]
history=[]
audits=[]
for a in archives:
    files,events,audit=read(a)
    audits.append(set(re.findall(r"'([^']+)' depends on axioms",audit)))
    same=sum(final.get(n)==v for n,v in files.items())
    history.append([a.name,events[-1][0],len(files),same,len(files.keys()-final.keys()),len(audits[-1])])
    print(history[-1])
save('snapshots.csv','archive last_log_local lean_files identical_to_final missing_in_final audited_names',history)
mods={n[:-5].removeprefix('Checks/').replace('/','.') for n in final}
# Compare v1 with the original checksums, independently of later module moves.
import hashlib
manifest = {name: sha for sha, name in
            (line.split(maxsplit=1) for line in Path('Checks/verified.sha256').read_text().splitlines())}
assert set(final)=={k for k in manifest if k.endswith('.lean')}
assert all(hashlib.sha256(v).hexdigest()==manifest[k] for k,v in final.items())
graph={}
module={}
kind={}
import sys
import gzip
cache = out/'declarations.tsv.gz'
if '--extract' in sys.argv:
    data = Path('.local/trajectory/deps.tsv').read_text()
    names = {l.split('\t')[2] for l in data.splitlines()}
    lines = []
    for line in data.splitlines():
        m,k,n,uses=line.split('\t')
        lines.append('\t'.join([m,k,n,' '.join(sorted(names & set(uses.split())))]))
    cache.write_bytes(gzip.compress(('\n'.join(lines)+'\n').encode(),mtime=0))
for line in gzip.decompress(cache.read_bytes()).decode().splitlines():
    m,k,n,uses=line.split('\t')
    if m not in mods|{'Routes','Clausen'}: continue
    graph[n]=set(uses.split())
    module[n]=m
    kind[n]=k
def reach(root):
    seen=set()
    todo=[root]
    while todo:
        n=todo.pop()
        if n in seen: continue
        seen.add(n)
        todo.extend(graph[n]&graph.keys())
    return seen
roots=['ramanujan_1103']+['RamanujanPi.Weber29.Trajectory.'+x for x in ('direct','viaDisc','viaAxis','viaAxisProduct','directFull','viaFull','viaOrder','control')]
paths=list(map(reach,roots))
goals=[n for n in graph if module[n] in mods and kind[n]=='F' and n!=roots[0]]
assert all(n.split('.')[-1].startswith('of_') for n in goals)
rows=[]
for n in goals:
    peers=sorted(t for t in paths[0] if module[t]==module[n] and kind[t]=='T' and '._' not in t and ".eq_" not in t)
    rows.append([n,module[n],*(int(n in p) for p in paths),sum(n in a for a in audits),' '.join(peers)])
save('goals.csv','theorem module original direct viaDisc viaAxis viaAxisProduct directFull viaFull viaOrder control snapshots_with_audit original_other_theorems_in_module',rows)
save('edges.csv','user dependency',((n,t) for n in sorted(graph) for t in sorted(graph[n]&graph.keys())))
print(len(rows),[len(set(goals)&p) for p in paths])
print('unreached',[(r[1],r[-2],len(r[-1].split())) for r in rows if not r[2]])
print('flips',[r[:7] for r in rows if len(set(r[3:6]))>1])
print('audit',len(audits[-1]),len(audits[-1]&paths[0]))
for p in paths[2:]:
    for diff in [paths[1]-p,p-paths[1]]:
        print(sorted(t.split('.')[-1] for t in diff if kind[t]!='D' and '._' not in t)[:25])
assert all(n in audits[-1] for n in goals)
for i in (2,3):
    diff=(paths[i]^paths[1])-set(roots)
    print('all changed project declarations vs direct',roots[i],len(diff))
    print(sorted(diff)[:15])

from itertools import combinations
labels = ['original']+[r.split('.')[-1] for r in roots[1:]]
stage = set(goals)
changes = []
for i,j in combinations(range(len(paths)),2):
    diff=(paths[i]^paths[j])-set(roots)
    changes.append([labels[i],labels[j],len(diff&stage),len(diff-stage),' '.join(sorted(diff&stage))])
save('pairs.csv','left right stage_changes other_changes flipped_stages',changes)
print('coverage',len(stage.intersection(set.union(*paths))))
print('stable',len(stage.intersection(set.intersection(*paths))))
print('vertices',len(graph))

assert len(records)==224 and len(history)==8
assert [r[2] for r in history]==[27,39,52,62,66,69,77,86]
assert all(r[2]==r[3] for r in history)
assert len(stage)==25 and len(stage&paths[0])==13
assert len(stage.intersection(set.union(*paths)))==25
assert len(stage.intersection(set.intersection(*paths)))==7
assert sum(not r[2] and bool(r[-1]) for r in rows)==9
for i,j,d in [(1,2,3),(3,4,1),(5,6,6),(1,8,0)]:
    delta=(paths[i]^paths[j])-set(roots)
    assert len(delta)==d and delta<=stage
print("All reported comparisons verified.")

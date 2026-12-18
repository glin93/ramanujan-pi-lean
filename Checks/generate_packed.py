"""Generate Lean expressions for the polynomial and quotient, never proof axioms."""
from pathlib import Path
from branch_certificate import B, quot

def tree(op, xs):
    if len(xs)==1:
        return xs[0]
    m=len(xs)//2
    return f"({op} {tree(op,xs[:m])} {tree(op,xs[m:])})"

def atom(c,i,j):
    return f"(atom ({c}) {i} {j})"

def encode(p):
    rows={}
    for (i,j),c in sorted(p.items()):
        rows.setdefault(j,[]).append(atom(c,i,0))
    def combine(lo,hi):
        if lo==hi:
            return tree("add",rows.get(lo,["(atom 0 0 0)"]))
        mid=(lo+hi)//2
        term=f"(add {combine(lo,mid)} (mul {atom(1,0,mid+1-lo)} {combine(mid+1,hi)}))"
        if 4 <= hi-lo < 9:
            name=f"block{lo}_{hi}"
            f.write(f"def {name} : CertExpr := {term}\n")
            return name
        return term
    return combine(0,max(rows))

file=Path(__file__).resolve().parents[1]/"RamanujanPi"/"Proof"/"PackedData.lean"
with file.open("w") as f:
    f.write("""import PolyCert.CertExpr

noncomputable section
open PolyCert
namespace RamanujanPi.Weber29.Certificate
open CertExpr
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
""")
    f.write("def B : CertExpr :=\n  "+tree("add",[atom(c,i,j) for (i,j),c in sorted(B.items())])+"\n")
    f.write("def Q : CertExpr :=\n  "+encode(quot).replace("(add (add (add","\n    (add (add (add")+"\n")
    f.write("""
def U := dx B
def V := dy B
def P := atom 1 0 1 * V
def N := atom 29 0 0 * P - atom 24 1 0 * U
def D (p : CertExpr) := atom 24 1 0 * (V * dx p - U * dy p)
def A := D N * P - N * D P
def C := V * P * N
def S := atom 1 29 24
def T2 := (atom 1 0 0 + atom 1 1 0) * (atom 1 0 0 + atom 1 1 0)
def S2 := (atom 1 0 0 + S) * (atom 1 0 0 + S)
def residual := atom 432 1 0 * V * C * C * S2 +
  atom 2 0 0 * T2 * S2 * (D A * C - A * D C) -
  T2 * S2 * V * A * A - atom 432 0 0 * S * T2 * V * V * V * N * N * N * N
def goal := residual - B * Q
end RamanujanPi.Weber29.Certificate
""")

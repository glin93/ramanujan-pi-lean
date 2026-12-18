"""Exact integer check of the polynomial identity needed by BranchEquation.lean.

This does not supply a Lean proof. Polynomials are sparse dictionaries in (t,z).
"""
from schwarzian import F, add, mul, dx, dy, x as t, y as z, one

B = {}
for (i,j), c in F.items():
    k, r = divmod(i+29*j-30, 24)
    assert r == 0 and k >= 0
    B[k,j] = c

V, U = dy(B), dx(B)

def D(p):
    return mul(24,t,add(mul(V,dx(p)),mul(-1,U,dy(p))))

def diff_num(n,d):
    return add(mul(D(n),d),mul(-1,n,D(d)))

P = mul(z,V)
N = add(mul(29,P),mul(-24,t,U))
A = diff_num(N,P)
C = mul(V,P,N)
s = {(29,24):1}
T = mul(add(one,t),add(one,t))
S = mul(add(one,s),add(one,s))
# 2 V C² T S times the differential equation, using C² H² = V² N⁴.
residual = add(mul(432,t,V,C,C,S),mul(2,T,S,diff_num(A,C)),
               mul(-1,T,S,V,A,A),mul(-432,s,T,V,V,V,N,N,N,N))
assert B[35,30] == -1 and max(B) == (35,30)
rem = residual.copy()
quot = {}
for i in range(max(k for k,j in rem),34,-1):
    for j in sorted((j for k,j in rem if k==i and j>=30),reverse=True):
        if (i,j) not in rem:
            continue
        c = -rem[i,j]
        quot[i-35,j-30] = c
        for (u,v),a in B.items():
            key = i-35+u,j-30+v
            rem[key] = rem.get(key,0)-c*a
            if not rem[key]:
                del rem[key]
assert not rem and residual == mul(B,quot), list(rem.items())[:3]
print(f"BranchEquation: {len(residual)} residual terms = {len(B)}-term B times {len(quot)}-term quotient, remainder 0")

"""Verify Weber 29 data from https://math.mit.edu/~drew/webermodpoly/phi1_29.new
Use x*y=-(1+i)r, x²+y²=(1-i)rd, e=r²+r⁻².
Reduce Φ(x,y) / (128(1+i)r^15) by Newton sums, then reciprocal symmetry.
"""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import hashlib, re

data = Path(__file__).with_name("phi1_29.new").read_bytes()
assert hashlib.sha256(data).hexdigest() == "41097eaa8c8cc44b59b21b432fe628000d0ea3a07bad4c005f088c935e309ecd"

def mul(x,y):
    a,b=x
    c,d=y
    return a*c-b*d,a*d+b*c

def power(z,n):
    out=(1,0)
    for _ in range(n):
        out=mul(out,z)
    return out

def newton(n):
    if n==0: return {0:2}
    if n==1: return {1:1}
    out={k+1:v for k,v in newton(n-1).items()}
    for k,v in newton(n-2).items():
        out[k]=out.get(k,0)-v
    return out

raw=Counter()
for row in data.decode().splitlines():
    i,j,c=map(int,re.findall(r'-?\d+',row))
    assert i>=j and (i-j)%2==0
    n=(i-j)//2
    for m,v in (newton(n) if n else {0:1}).items():
        l=(n-m)//2
        a,b=mul(power((-1,-1),j),mul(power((1,-1),m),power((0,2),l)))
        assert a==b and (c*v*a)%128==0
        raw[m,n+j-15]+=c*v*a//128

poly=Counter()
for (m,k),c in raw.items():
    assert k%2==0 and raw[m,-k]==c
    if k<0: continue
    for j,v in (newton(k//2) if k else {0:1}).items():
        poly[m,j]+=c*v

def partial(axis):
    return sum(c*(i if axis==0 else j)*5**(i-(axis==0))*2**(j-(axis==1))
               for (i,j),c in poly.items() if (i if axis==0 else j))

assert sum(c*5**i*2**j for (i,j),c in poly.items())==0
slope=Fraction(-partial(1),partial(0))
assert 8*slope/12==Fraction(2206,9801)
print("P(5,2)=0",partial(0),partial(1),slope,8*slope/12)

def expression(p):
    terms=[]
    for (i,j),c in sorted(p.items(),reverse=True):
        if not c: continue
        factors=[str(abs(c))]
        for var,n in [('d',i),('e',j)]:
            if n: factors.append(var if n==1 else f'{var}^{n}')
        terms.append((' + ' if c>0 else ' - ')+' * '.join(factors))
    return ('\n   '.join(terms)).strip().removeprefix('+ ')

A,B=Counter(),Counter()
for (i,j),c in poly.items():
    for k in range(i):
        A[i-1-k,j]+=c*5**k
    for k in range(j):
        B[0,j-1-k]+=c*5**i*2**k
target=Path(__file__).resolve().parents[1]/'RamanujanPi'/'Curve.lean'
defs='\n\n'.join(f'def {name} {args} : ℝ :=\n    {expression(p)}'
    for name,args,p in [('curve','(d e : ℝ)',poly),('leftFactor','(d e : ℝ)',A),('rightFactor','(e : ℝ)',B)])
if __name__=='__main__':
    assert defs in target.read_text(), "Lean coefficients differ from MIT data"

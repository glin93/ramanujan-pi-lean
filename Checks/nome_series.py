"""Exact finite diagnostics only. This is not a proof of a modular equation."""
from math import factorial
from weber29 import poly

def mul(a,b):
    n=len(a)
    assert n == len(b)
    out=[0]*n
    nz=[(j,c) for j,c in enumerate(b) if c]
    for i,x in enumerate(a):
        if not x: continue
        for j,y in nz:
            if i+j>=n: break
            out[i+j]+=x*y
    return out

def plus(a,b,k=1):
    return [x+k*y for x,y in zip(a,b,strict=True)]

def shift(a,n):
    return ([0]*n+a)[:len(a)]

def powers(a,n):
    out=[[1]+[0]*(len(a)-1)]
    for _ in range(n): out.append(mul(a,out[-1]))
    return out

def prod(n,step):
    a=[1]+[0]*(n-1)
    for i in range(step,n,step):
        for j in range(n-1,i-1,-1): a[j]+=a[j-i]
    return a

def inverse(a):
    assert a[0]==1
    out=[1]
    nz=[(j,c) for j,c in enumerate(a) if c and j]
    for i in range(1,len(a)):
        out.append(-sum(c*out[i-j] for j,c in nz if j<=i))
    return out

def weber(n):
    # t=q^(1/6), u=U(q^29), v=1/U(q), U(q)=sqrt(2)*q^(1/12)*A(q)^2.
    a,b=prod(n,6),prod(n,174)
    d=plus(mul(a,inverse(b)),shift(mul(b,inverse(a)),14),-1)
    ab=mul(a,b)
    sq=mul(ab,ab)
    e=plus(inverse(sq),shift(sq,30),4)
    dp,ep=powers(d,15),powers(e,7)
    out=[0]*n
    for (i,j),c in poly.items():
        k=105-7*i-15*j
        assert k>=0
        out=plus(out,shift(mul(dp[i],ep[j]),k),c*2**(7-j))
    assert not any(out),next((i,c) for i,c in enumerate(out) if c)
    print(f"128 t^105 P(d,e): all {n} integer coefficients vanish")

def period(n):
    # x=64 q A(q)^24 / (1+64 q A(q)^24). Compare Y(x)^2 and q*x'/(x*(1-x)).
    unit=[1]+[0]*(n-1)
    den=plus(unit,shift(powers(prod(n,1),24)[-1],1),64)
    w=shift(mul(powers(prod(n,1),24)[-1],inverse(den)),1)
    y=[0]*n
    for i in reversed(range(n)):
        y=mul(y,w)
        c,r=divmod(factorial(4*i),factorial(2*i)*factorial(i)**2)
        assert r==0
        y[0]+=c
    rhs=unit.copy()
    for j in range(1,n):
        for k in range(1,(n-1)//j+1):
            rhs[j*k]+=24*j*(-1)**(k-1)
    assert mul(y,y)==rhs
    print(f"Y(x(q))^2: all {n} integer coefficients agree")

if __name__=='__main__':
    period(161)
    weber(961)

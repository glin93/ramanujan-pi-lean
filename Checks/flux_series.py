"""Finite exact tests of the flux equation and the equivalent level-two identity."""
from nome_series import prod, plus, shift, inverse, powers, mul

def euler(a):
    return [i*v for i,v in enumerate(a)]

def flux(n):
    unit=[1]+[0]*(n-1)
    p=shift(powers(prod(n,1),24)[-1],1)
    x=mul([64*t for t in p],inverse(plus(unit,p,64)))
    L=unit.copy()
    for j in range(1,n):
        for k in range(1,(n-1)//j+1):
            L[j*k]+=24*j*(-1)**(k-1)
    # A=E2, C=E4 from divisor sums. p=Delta(q²)/Delta(q).
    A,C=unit.copy(),unit.copy()
    for j in range(1,n):
        for k in range(j,n,j):
            A[k]-=24*j
            C[k]+=240*j**3
    C2=[0 if i%2 else C[i//2] for i in range(n)]
    checks={
        "12 DA = A²-C": plus(plus(mul(A,A),C,-1),euler(A),-12),
        "C+4C₂ = 5L²": plus(plus(C,C2,4),mul(L,L),-5),
        "C-C₂ = 16p(16C₂-C)": plus(plus(C,C2,-1),mul(p,plus(C,C2,-16)),16),
    }
    for label, coeffs in checks.items():
        if any(coeffs):
            raise ValueError((label,next((i,t) for i,t in enumerate(coeffs) if t)))
        print(f"{label}: all {n} integer coefficients agree")
    dl=euler(L)
    a=mul(L,euler(dl))
    b=mul(dl,dl)
    c=mul(mul(x,plus(unit,x,-1)),powers(L,4)[4])
    delta=[8*u-12*v-3*w for u,v,w in zip(a,b,c)]
    assert not any(delta), next((i,x) for i,x in enumerate(delta) if x)
    print(f"8 L D²L - 12 (DL)² - 3 x(1-x)L⁴: all {n} integer coefficients vanish")

if __name__=='__main__':
    flux(513)

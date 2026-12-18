"""Numerical checks of the two analytic targets, independent of implicit root finding."""
import mpmath as m
from weber29 import poly
m.mp.dps = 220

def product(q):
    return m.sqrt(2) * m.exp(m.log(q)/12 + 2*m.fsum(
        m.log1p(q**n) for n in range(1, 1+int(-210*m.log(10)/m.log(q)))))

def nome(s):
    x = s**12/(1+s**12)
    p = m.mpf(1)/4
    return m.exp(-m.sqrt(2)*m.pi*m.hyp2f1(p,3*p,1,1-x)/m.hyp2f1(p,3*p,1,x))

for value in ['0.001','0.01','0.1','0.3','0.5','0.8']:
    q = m.mpf(value)
    u,v = product(q**29), 1/product(q)
    d = 1/m.sqrt(u*v)-m.sqrt(u*v)
    e = u/v + v/u
    terms = [c*d**i*e**j for (i,j),c in poly.items()]
    residual = abs(m.fsum(terms))/m.fsum(map(abs,terms))
    inv = abs(nome(1/v)/q-1)
    print(value,m.nstr(inv,6),m.nstr(residual,6))
    assert max(inv,residual)<m.mpf('1e-130')

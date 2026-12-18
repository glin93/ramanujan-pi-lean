"""Diagnostic samples only. Run with uv run --with mpmath==1.3.0 Checks/branch_points.py."""
import mpmath as m
from weber29 import poly

m.mp.dps = 120
def P(d, e, i=0, j=0):
    return m.fsum(c * (a if i else 1) * (b if j else 1) * d**(a-i) * e**(b-j)
                  for (a,b),c in poly.items() if a>=i and b>=j)

def Y(x):
    return m.hyp2f1(m.mpf(1)/4, m.mpf(3)/4, 1, x)

def odds(s):
    return s**12 / (1+s**12)

for k in [-100,-40,-10,-1,0,1,10,40,100]:
    h = m.mpf(k)/1000
    e = 2*m.cosh(2*h)
    d = m.findroot(lambda x: P(x,e), 5, solver='newton', df=lambda x: P(x,e,1))
    c = m.sqrt(d*d+4)
    v = -P(d,e,0,1)/P(d,e,1)*4*m.sinh(2*h)
    x = odds(m.exp(h)*(c-d)/2)
    b = 1-odds(m.exp(-h)*(c-d)/2)
    mult = m.sqrt(29*(c+v)/(c-v))
    delta = abs(Y(b) - mult*Y(x))
    ratio = abs(Y(1-x)/Y(x) - 29*Y(1-b)/Y(b))
    print(m.nstr(h,4),m.nstr(d,15),m.nstr(delta,6),m.nstr(ratio,6))
    assert max(delta,ratio) < m.mpf('1e-100')

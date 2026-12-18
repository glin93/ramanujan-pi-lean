"""Numerical cross-check only. Run with uv run --with mpmath Checks/periods.py."""
import mpmath as m

m.mp.dps = 100
z = 1 / m.mpf(99)**4
a = (1 - m.sqrt(1-z))/2
b = 1-a
p = m.mpf(1)/4
def Y(x):
    return m.hyp2f1(p, 3*p, 1, x)
def D(x):
    return 3*p*p*m.hyp2f1(1+p, 1+3*p, 2, x)
errors = {
    "square": m.hyper([p,2*p,3*p],[1,1],z) - Y(a)**2,
    "ratio": Y(b)/Y(a) - m.sqrt(29),
    "Wronskian": m.sqrt(2)*a*b*(D(a)*Y(b)+Y(a)*D(b))-1/m.pi,
    "derivative": a*b*(D(b)-m.sqrt(29)*D(a))/Y(a)-m.mpf(2206)/9801,
}
for label, error in errors.items():
    print(label, m.nstr(abs(error), 5))
    assert abs(error) < m.mpf("1e-85")

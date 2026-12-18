"""Exact polynomial test over Z[X,Y]. This is independent of the Lean proof.
X=sqrt(U(q)), Y=sqrt(U(q^29)), F=(XY)^15 P(X/Y-Y/X,(XY)^2+(XY)^(-2)).
D = F_Y partial_X - F_X partial_Y. pair(z,Dz) represents numerator
and denominator of 2 Schwarzian_D(z) + (1/z²-432 z^22/(1+z^24)^2)(Dz)^2.
Check the cross product is divisible by F using its monic leading X term.
"""
from weber29 import poly
from collections import Counter
from math import comb
F=Counter()
for (i,j),c in poly.items():
 for a in range(i+1):
  for b in range(j+1):
   F[15+i-2*a+2*j-4*b,15-i+2*a+2*j-4*b]+=c*(-1)**a*comb(i,a)*comb(j,b)
F={k:v for k,v in F.items() if v}
assert len(F)==34 and F[30,0]==1 and min(i+29*j for i,j in F)==30
def add(*ps):
 z=Counter()
 for p in ps:z.update(p)
 return {k:v for k,v in z.items() if v}
def mul(*ps):
 p={(0,0):1}
 for b in ps:
  if type(b)==int:p={k:b*v for k,v in p.items()};continue
  r=Counter()
  for (i,j),v in p.items():
   for (l,m),w in b.items():r[i+l,j+m]+=v*w
  p={k:v for k,v in r.items() if v}
 return p
x={(1,0):1};y={(0,1):1};one={(0,0):1}
def dx(p):return {(i-1,j):i*c for (i,j),c in p.items() if i}
def dy(p):return {(i,j-1):j*c for (i,j),c in p.items() if j}
a,b=dy(F),mul(-1,dx(F))
def D(p):return add(mul(a,dx(p)),mul(b,dy(p)))
def pair(z,t):
 r=add(one,mul(*[z]*24))
 den=mul(z,z,r,r)
 num=add(mul(r,r),mul(-432,*[z]*24))
 t2=D(t)
 return add(mul(den,add(mul(2,D(t2),t),mul(-3,t2,t2))),mul(num,t,t,t,t)),mul(den,t,t)
A,B=pair(x,a);C,E=pair(y,b)
R=add(mul(A,E),mul(-1,C,B))
print('residual terms',len(R))
Q={}
for i in range(max(u for u,v in R),29,-1):
 for u,j in list(R):
  if u!=i:continue
  c=R[u,j]
  Q[i-30,j]=c
  for (k,l),v in F.items():
   e=i-30+k,j+l
   R[e]=R.get(e,0)-c*v
   if not R[e]:del R[e]
print('quotient',len(Q),'remainder',len(R),list(R.items())[:2])
assert not R

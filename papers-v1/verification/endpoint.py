import sympy as s
from itertools import product
p,t=s.symbols("p t")
z=(1-p)/(3*p)
a,b=1-p/2,1-p+p*p/3
steps=[v for v in product((-1,0,1),repeat=2) if any(v)]
def weight(v):
    if all(v): return 1
    return 1-5*p/3 if v[0] else 1-5*p/4
for v in steps:
    total=0
    for w in steps:
        x,y=map(abs,(v[0]+w[0],v[1]+w[1]))
        if max(x,y)!=2: continue
        k=(3-x)*(3-y)
        total+=p*z**w[0]*([0,1,a,b][k] if x==2 else 1)*weight(w)
    gap=weight(v)-total
    # p=1/(4+t) maps t>=0 onto (0,1/4].
    for poly in s.cancel(gap.subs(p,1/(4+t))).as_numer_denom():
        assert all(c>=0 for c in s.Poly(poly,t).all_coeffs())
        assert poly.subs(t,0)>0
    print(v,s.factor(gap))
print("All eight weighted row gaps positive for 0 < p <= 1/4.")

"""Finite rational examples. Run python examples.py with SymPy 1.14."""
from itertools import combinations,product
from collections import defaultdict
from sympy import Matrix,diag,Rational
from math import prod

def solve(n,r,clip=False):
    o=(0,0)
    box=set(product(range(-r,r+1),repeat=2))
    cols=[s for j in range(1,n+1) for s in combinations(sorted(box-{o}),j)]
    rows=defaultdict(lambda:[0]*len(cols))
    edges=[(1,0),(0,1)]
    for e in edges:
        rows[e,()]
        for j,s in enumerate(cols):
            for sign,(a,b) in [(1,e),(-1,o)]:
                t=tuple((x+a,y+b) for x,y in s if (x+a,y+b) not in (e,o))
                if not clip or set(t)<=box:
                    rows[e,t][j]+=sign
    A=Matrix(list(rows.values()))
    h=Matrix([int(e==edges[0] and not t) for e,t in rows])
    D=diag(*(8**n if len(t)<n else 1 for e,t in rows))
    piv=A.rref()[1]
    X=A[:,list(piv)]
    y=(X.T*D*X).inv()*X.T*D*(-h)
    x=Matrix.zeros(len(cols),1)
    for j,k in enumerate(piv): x[k]=y[j]
    res=h+A*x
    assert (A.T*D*res).is_zero_matrix
    cost=(res.T*D*res)[0]
    assert cost>0 and cost.is_Rational
    if r==1 and not clip:
        # Independent endpoint evaluation and Walsh transformation.
        expected=dict(zip(rows,res))
        check=0
        for e in edges:
            free=sorted((box|{(a+e[0],b+e[1]) for a,b in box})-{o,e})
            vals=[]
            for bits in range(1<<len(free)):
                z={v:1-2*((bits>>i)&1) for i,v in enumerate(free)}
                z[o]=z[e]=1
                def f(a,b):
                    return sum(t*prod(z[i+a,j+b] for i,j in s) for s,t in zip(cols,x) if t)
                vals.append(int(e==edges[0])+f(*e)-f(0,0))
            for i in range(len(free)):
                mask=1<<i
                for j in range(len(vals)):
                    if j&mask: continue
                    a,b=vals[j],vals[j+mask]
                    vals[j],vals[j+mask]=a+b,a-b
            for j,v in enumerate(vals):
                t=tuple(u for k,u in enumerate(free) if (j>>k)&1)
                a=Rational(v,len(vals))
                assert a==expected.get((e,t),0)
                check+=a*a*(8**n if len(t)<n else 1)
        assert check==cost
    return cost

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    for n,r in [(1,1),(2,1),(3,1),(1,2)]:
        print(n,r,solve(n,r),flush=True)
    bad=solve(1,1,True)
    assert bad!=solve(1,1)
    print("Clipped-output mutation detected:",bad)

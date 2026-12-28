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
    import sympy as sp
    low=[i for i,(e,t) in enumerate(rows) if len(t)<n]
    high=[i for i,(e,t) in enumerate(rows) if len(t)==n]
    B=A[low,:]
    b=-h[low,:]
    K=A[high,:]
    row=[]
    for e,t in rows:
        l=max([-x for x,y in t]+[0])
        d=max([x-1 for x,y in t]+[0])
        row.append(int(e==edges[0] and all(y==0 for x,y in t) and l+d<=r))
    v=Matrix(row)
    assert (A.T*v).is_zero_matrix and (v.T*h)[0]==1
    for j in range(n+1):
        assert sum(z for z,(e,t) in zip(row,rows) if len(t)==j)==(j+1)*sp.binomial(r,j)
    if n>r:
        assert not any(row[i] for i in high)
        return 'infeasible'
    M=(K.T*K).row_join(B.T).col_join(B.row_join(sp.zeros(B.rows)))
    rhs=sp.zeros(K.cols,1).col_join(b)
    sol,params=M.gauss_jordan_solve(rhs)
    sol=sol.subs(dict.fromkeys(params,0))
    assert M*sol==rhs
    z=K*sol[:K.cols,:]
    cost=z.dot(z)
    assert cost*(n+1)*sp.binomial(r,n)>=1
    return cost

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for n,r in [(1,1),(2,1),(1,2),(2,2)]:
        print(n,r,solve(n,r),flush=True)

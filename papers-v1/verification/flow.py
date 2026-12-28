"""Exact finite flow systems. Requires SymPy, with assertions enabled."""
from itertools import combinations,product
from collections import defaultdict
from sympy import zeros, Rational, binomial, Matrix
from exact import solve

O=(0,0)
dirs=((1,0),(0,1))
def flow(n,r):
    box=set(product(range(-r,r+1),repeat=2))
    cols=[]
    for i,(x,y) in enumerate(dirs):
        free=sorted((box & {(a+x,b+y) for a,b in box})-{O,(x,y)})
        for j in range(1,n+1):
            cols.extend((i,t) for t in combinations(free,j))
    # Divergence rows based at zero. S containing zero reduces to S minus zero.
    rows=defaultdict(dict)
    rhs=defaultdict(int)
    for k,(i,t) in enumerate(cols):
        x,y=dirs[i]
        for sign in [1,-1]:
            shifted=t if sign==1 else tuple((a-x,b-y) for a,b in t)
            for ext in [(),((sign*x,sign*y),)]:
                s=tuple(sorted(shifted+ext))
                if len(s)<=n:
                    rows[s][k]=rows[s].get(k,0)+sign
    for sign in [1,-1]:
        s=((sign,0),)
        rhs[s]=-sign
        rows[s]
    A=zeros(len(rows),len(cols))
    for j,row in enumerate(rows.values()):
        for k,v in row.items():
            A[j,k]=v
    b=Matrix([rhs[s] for s in rows])
    if r<n:
        assert A.rank()<A.row_join(b).rank()
        return 'infeasible'
    Q=zeros(len(cols))
    for k,(_,t) in enumerate(cols):
        Q[k,k]=int(len(t)==n)
    M=Q.row_join(A.T).col_join(A.row_join(zeros(A.rows)))
    h=zeros(A.cols,1).col_join(b)
    v,p=M.gauss_jordan_solve(h)
    v=v.subs(dict.fromkeys(p,0))
    assert M*v==h
    z=v[:A.cols,:]
    cost=z.dot(Q*z)
    check=[k for k,(i,t) in enumerate(cols) if i==0 and len(t)==n
           and all(x in (0,1) and y!=0 for x,y in t)
           and len({y for x,y in t})==n
           and max([0]+[y for x,y in t])-min([0]+[y for x,y in t])<=r]
    assert len(check)==2**n*(n+1)*binomial(r,n)
    assert sum(z[k] for k in check)==(-2)**n
    assert cost*(n+1)*binomial(r,n)>=2**n
    assert cost*solve(n,r)>=1
    return cost
if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    for n,r in [(1,1),(2,1),(1,2),(2,2)]:
        print(n,r,flow(n,r),flush=True)


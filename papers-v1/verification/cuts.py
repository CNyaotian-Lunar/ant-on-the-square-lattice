from collections import Counter
from itertools import product

def convolve(F,B,M):
    out=F.copy()
    for (k,n,b),u in F.items():
        for (l,m,c),v in B.items():
            if k+l<=M:
                out[k+l,n+m,b+c]+=u*v
    return out

def audit(diagonal,M):
    steps=[(x,y) for x,y in product(range(-1,2),repeat=2)
           if (x or y) and (diagonal or x*y==0)]
    def neighbours(A):
        return {(x+i,y+j) for x,y in A for i,j in steps if x+i>=0}-A
    B,F,wrong=Counter(),Counter(),Counter()
    animals={frozenset([(0,0)])}
    for size in range(1,M+1):
        for A in animals:
            m=max(x for x,y in A)
            cols=[{y for x,y in A if x==i} for i in range(m+1)]
            if len(cols[-1])!=1: continue
            b=sum(x<=m for x,y in neighbours(A))
            key=(size,m+1,b)
            B[key]+=1
            if not any(len(u)==1 and u==v for u,v in zip(cols,cols[1:])):
                F[key]+=1
            if not any(len(u)==len(v)==1 for u,v in zip(cols,cols[1:])):
                wrong[key]+=1
        if size<M:
            animals={A|{v} for A in animals for v in neighbours(A) if v[0]>0}
    assert convolve(F,B,M)==B
    print(len(steps),'neighbours, size <=',M,'animals',sum(B.values()),'irreducible',sum(F.values()))
    if diagonal:
        bad=convolve(wrong,B,M)
        k=min(k for k in B.keys()|bad.keys() if B[k]!=bad[k])
        print('Allowing tilted cuts fails at',k,'expected',B[k],'got',bad[k])
        assert k[0]==2

audit(False,7)
audit(True,6)

"""Test the strip identity on a full basis of radius-one potentials."""
from itertools import product
from collections import Counter
from fractions import Fraction as F

def check(e,h,w=3):
    def proj(s):
        return frozenset((x%w,y-(x//w)*h) for x,y in s)
    def add(c,key,v):
        c[key]+=v
        if not c[key]: del c[key]
    sites=[t for t in product(range(-1,2),repeat=2) if t!=(0,0)]
    lifts=set()
    ends={(0,0),e}
    for mask in range(256):
        s={t for i,t in enumerate(sites) if mask>>i&1}
        lhs,rhs=Counter(),Counter()
        for u,sign in (((0,0),-1),(e,1)):
            t={(x+u[0],y+u[1]) for x,y in s}
            for width,k in ((w,1),(w-1,-1)):
                for left in range(u[0]-width+1,u[0]+1):
                    if all(left<=x<left+width for x,y in t):
                        add(lhs,proj(t)-proj(ends),sign*k)
            t-=ends
            xs=[x for x,y in t|ends]
            if max(xs)-min(xs)<w:
                assert len(proj(t))==len(t) and not proj(t)&proj(ends)
                add(rhs,proj(t),sign)
                lifts.add(frozenset(t))
        assert lhs==rhs,(e,h,s,lhs,rhs)
    fibres=Counter(map(proj,lifts))
    assert max(fibres.values())<=w
    # All-ones coefficients, density 1/3 and squared single-site norm 1/2.
    norm=sum(F(1,2)**len(t) for t in lifts)
    new=sum(n*n*F(1,2)**len(t) for t,n in fibres.items())
    assert new<=w*norm
    return len(lifts),max(fibres.values()),new/norm
for edge in [(1,0),(0,1),(1,1),(1,-1)]:
    for shift in range(-4,5):
        print(edge,shift,*check(edge,shift))

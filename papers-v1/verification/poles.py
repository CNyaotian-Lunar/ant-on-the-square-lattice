"""Finite checks for the moving pole theorem."""
from math import comb
import sympy as s
z=s.Symbol("z")
def boundary(A):
    return {(x+u,y+v) for x,y in A for u,v in [(0,1),(1,0),(-1,0),(0,-1)]}-A
def normalize(A):
    a,b=min(A)
    return frozenset((x-a,y-b) for x,y in A)
def resolvent(A):
    pts=sorted(A)
    edges=[(i,j) for i,(a,b) in enumerate(pts) for j,(x,y) in enumerate(pts)
           if (x-a,y-b) in [(1,0),(0,1)]]
    D=s.zeros(len(edges),len(A))
    for k,(i,j) in enumerate(edges):
        D[k,i]=-1
        D[k,j]=1
    h=D*s.Matrix([a for a,b in pts])
    M=(1-z)*s.eye(len(edges))+z*D*D.T/8
    return s.cancel((h.T*M.inv(method="DM")*h)[0])
def check():
    if not __debug__: raise RuntimeError("Enable assertions")
    shapes={frozenset({(0,0)})}
    B=[s.Integer(0)]*4
    for m,expected in enumerate((2,6,19,63),2):
        shapes={normalize(A|{p}) for A in shapes for p in boundary(A)}
        assert len(shapes)==expected
        for A in sorted(shapes,key=sorted):
            R=resolvent(A)
            for j in range(m-2,len(B)):
                k=j+2-m
                B[j]+=(-1)**k*comb(len(boundary(A)),k)*R
        n=m-2
        B[n]=s.cancel(B[n])
        F=s.Poly(s.minpoly(4/(3+s.cos(s.pi/m)),z),z,domain=s.QQ)
        def den(j): return s.Poly(B[j].as_numer_denom()[1],z,domain=s.QQ)
        assert den(n).rem(F).is_zero and not den(n).rem(F**2).is_zero
        assert all(not den(j).rem(F).is_zero for j in range(n))
        assert B[n].subs(z,0)==int(n==0)
        assert B[n].diff(z).subs(z,0)==[s.Rational(3,4),s.Rational(1,4),0,0][n]
        print(n,len(shapes),F.as_expr(),s.factor(B[n]),flush=True)
if __name__=="__main__": check()


from math import comb
from fractions import Fraction as F
cases=0
for R in range(2,18):
    M=(2*R+1)**2-1
    b,s=F(1,(M+1)**4),F(1,R**2)
    assert M*b/s<1 and M**3*b<1
    for N in range(1,R+1):
        for m in (R,R+1,2*R,M):
            total=F(0)
            for j in range(N+1):
                v=comb(m,j)*comb(M-j,N-j)*M**(N-j)*b**(m-j)*(1-b)**(M-m)
                upper=s**(m-N)*(M*b/s)**(m-N)*(M**3*b)**(N-j)
                assert v<=upper
                total+=v
                cases+=1
            assert total<=s**(m-N)/(1-M**3*b)
for M in range(1,10):
    for N in range(1,M+1):
        for m in range(N,M+1):
            D=(1<<m)-1
            counts=[0]*(N+1)
            for T in range(1<<M):
                if T.bit_count()!=N: continue
                B=T&D
                while True:
                    counts[B.bit_count()]+=1
                    if not B:break
                    B=(B-1)&T&D
            assert counts==[comb(m,j)*comb(M-j,N-j) for j in range(N+1)]
print('exact weighted bounds',cases,'subset counts through 9 sites')


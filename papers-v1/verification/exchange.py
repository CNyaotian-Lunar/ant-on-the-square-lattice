from itertools import combinations
from sympy import zeros,Rational
for t in [1,2,3]:
 sets=list(map(set,combinations(range(4),t)))
 L=zeros(len(sets))
 for i,j in combinations(range(len(sets)),2):
  d=sets[i]^sets[j]
  if len(d)!=2: continue
  a,b=d
  w=Rational(1,2) if (a-b)%2 else 1
  L[i,i]+=w
  L[j,j]+=w
  L[i,j]=L[j,i]=-w
 ev=sorted(v for v,m in L.eigenvals().items() for _ in range(m))
 print(t,ev)
 assert ev==([0,2,3,3,3,5] if t==2 else [0,2,3,3])

from itertools import combinations, product
from collections import Counter
paths=[frozenset((x,0) for x in range(1,4))]
for i,h in product((1,2),(-1,1)):
    paths.append(frozenset([(x,0) for x in range(1,i+1)]+[(x,h) for x in range(i,4)]))
assert sorted(map(len,paths))==[3,4,4,4,4]
assert min(len(a|b) for a,b in combinations(paths,2))==5
sites=sorted(set.union(set(),*paths))
coeff=Counter()
for k in range(1,6):
    for events in combinations(paths,k):
        coeff[len(set.union(set(),*events))]+=(-1)**(k+1)
print('Success coefficients',sorted(coeff.items()))
for bits in product((0,1),repeat=len(sites)):
    opened=set(s for s,b in zip(sites,bits) if b)
    hits=sum(path<=opened for path in paths)
    assert hits-hits*(hits-1)//2<=int(hits>0)
print('Configurations checked',2**len(sites))

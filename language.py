from itertools import product
from collections import Counter
from search import prime, edges
from math import gcd
D=('3737','7117','7711')
assert set(map(int,D))<=edges(777).keys() and gcd(3380,3974)==2
counts=Counter()
fail=[]
for A in ('','2','3','5','7','11','13','17','19','23','29','31','37'):
 for B in ('','3','7','11','13','17','19','23','29','31','37'):
    for k in (1,2,3):
        z=next((int(A+'333'+''.join(w)+B) for w in product(D,repeat=k) if prime(int(A+'333'+''.join(w)+B))),None)
        if z is not None:
            counts[k]+=1;break
    else:
        fail.append((A,B))
print(counts,'no prime through 3 blocks',len(fail),fail[:10])
for u in range(1,200):
 if gcd(10,u)==1:
    T={0}
    for _ in range(max(1,u-1)):
        T={(10000*t+d)%u for t in T for d in map(int,D)}
    assert len(T)==u
print('equal-width language residue test passed')

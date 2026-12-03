from math import gcd
from search import edges
image={3113,3311,3337}
assert image<=edges(333).keys()
for u in range(1,160):
    if gcd(u,10)!=1: continue
    S={0}
    for k in range(u-1):
        t=pow(10,(k+2)**2,u)
        S={(x+t*d)%u for x in S for d in (0,198,224)}
    assert len(S)==u
print('333 switch and arbitrary-position sample for coprime moduli below 160 verified')

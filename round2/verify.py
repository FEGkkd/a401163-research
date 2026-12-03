"""Independent positive certificate checker, no use of the BFS or sympy."""
from array import array
from functools import lru_cache
from itertools import count
from math import gcd, isqrt, log10
from pathlib import Path
from struct import iter_unpack
table=bytearray(b'\1')*10001
table[:2]=b'\0\0'
for p in range(2,101):
    if table[p]:
        table[p*p::p]=bytes((10000-p*p)//p+1)
primes=[p for p,t in enumerate(table) if t]
@lru_cache(100000)
def factor_word(n):
    assert n>=2
    result=[]
    for p in primes:
        if p*p>n:break
        while n%p==0:
            result.append(str(p))
            n//=p
    if n>1:result.append(str(n))
    return ''.join(result),len(result)>1

seen=set()
parents={}
for x,y,mask in iter_unpack('<IIB',Path('round2/edges8.bin').read_bytes()):
    assert y not in seen
    if x:
        assert x in seen and x<y
        w=str(x)
        assert mask>>(len(w)-1)==1
        cuts=[j+1 for j in range(len(w)) if mask&(1<<j)]
        pieces=[w[a:b] for a,b in zip([0]+cuts,cuts)]
        assert all(p[0]!='0' and int(p)>=2 for p in pieces)
        parts=[factor_word(int(p)) for p in pieces]
        assert any(composite for _,composite in parts)
        assert ''.join(t for t,_ in parts)==str(y)
        if y<=9999999:parents[y]=(x,pieces)
    else:assert mask==0 and set(str(y))=={'7'}
    seen.add(y)
D=[x for x in seen if x>=10**7]
assert len(D)==1340594 and all(gcd(x,10)==1 for x in D)
assert gcd(*(x-D[0] for x in D))==2
print('independently replayed',len(seen),'tree vertices; eight-digit blocks',len(D),'alpha',log10(len(D))/8)
x=3337333;path=[]
while x in parents:
    a,p=parents[x];path.append((a,p,x));x=a
print('two separated active blocks:',list(reversed(path)))

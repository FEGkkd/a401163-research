"""Exact split and inverse operators. BFS restricts expanded nodes, never labels a miss false."""
from functools import lru_cache
from collections import deque, Counter
from math import prod
from sympy import isprime, factorint, primerange
import json

@lru_cache(None)
def prime(n):
    if n >= 2**64:
        raise ValueError("outside deterministic primality range")
    return bool(isprime(n))

@lru_cache(None)
def factors(n):
    return tuple(int(p) for p,e in sorted(factorint(n).items()) for _ in range(e))

def splits(w, accept):
    if not w:
        yield ()
        return
    if w[0] == '0':
        return
    for i in range(1,len(w)+1):
        a=int(w[:i])
        if a>=2 and accept(a):
            for tail in splits(w[i:],accept):
                yield (a,)+tail

@lru_cache(None)
def edges(n):
    out={}
    for s in splits(str(n), lambda _:True):
        if any(not prime(v) for v in s):
            m=int(''.join(str(p) for v in s for p in factors(v)))
            assert m>n
            out[m]=s
    return out

def predecessors(m):
    # A segment corresponds exactly to a nondecreasing run of prime tokens.
    def groups(t):
        if not t:
            yield ()
        for i in range(1,len(t)+1):
            if i>1 and t[i-2]>t[i-1]:
                break
            for tail in groups(t[i:]):
                yield (prod(t[:i]),)+tail
    out=set()
    for t in splits(str(m),prime):
        for g in groups(t):
            if len(g)<len(t):
                out.add(int(''.join(map(str,g))))
    return out

def bfs(n):
    queue=deque([(n,[])])
    seen={n}
    while queue:
        x,path=queue.popleft()
        for y,s in edges(x).items():
            step=[x,s,y]
            if y<2**64 and prime(y):
                return path+[step]
            if len(path)<5 and y<10**8 and y not in seen:
                queue.append((y,path+[step]))
                seen.add(y)
    return None

if __name__=='__main__':
    roots=[int(p) for p in primerange(12504,200000) if str(p).count('0')>=2]
    selected=[p for p in roots if len(edges(p))==1]
    rows=[]
    inverse_checks=0
    for p in selected:
        m=next(iter(edges(p)))
        if m<10**10:
            pred=predecessors(m)
            assert p in pred and all(m in edges(x) for x in pred)
            inverse_checks+=1
        rows.append((p,bfs(p)))
    json.dump(rows,open('paths.json','w'))
    print('two-zero primes',len(roots),'unique successor',len(selected),'inverse checked',inverse_checks)
    print('witness lengths (0 means censored)',Counter(len(path or []) for _,path in rows))
    if rows: print('long example',max(rows,key=lambda row:len(row[1] or [])))

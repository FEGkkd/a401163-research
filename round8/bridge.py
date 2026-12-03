"""Search only local first-boundary rules. Masks mark cuts after zero-indexed digits."""
from itertools import combinations
from math import isqrt, prod
from functools import lru_cache

@lru_cache(None)
def factors(n):
    out = []
    a = 2
    while a*a <= n:
        while n%a == 0:
            out.append(a)
            n //= a
        a += 1 if a == 2 else 2
    return out + ([n] if n>1 else [])

def prime(n):
    return n>=2 and factors(n)==[n]

def cuts(s, boundary):
    for m in range(1 << (len(s)-1)):
        if m & (1 << (boundary-1)):
            continue
        ends = [0]+[i+1 for i in range(len(s)-1) if (m>>i)&1]+[len(s)]
        parts = [s[i:j] for i,j in zip(ends, ends[1:])]
        if any(t.startswith('0') or t=='1' for t in parts):
            continue
        idx = next(i for i,(x,y) in enumerate(zip(ends,ends[1:])) if x<boundary<y)
        fs = [factors(int(t)) for t in parts]
        if len(fs[idx])==1:
            continue
        out = int(''.join(str(p) for row in fs for p in row))
        yield parts, out, prime(out)

def rules(p,q):
    a,b=str(p),str(q)
    return [list(cuts(s+a+b,len(s+a))) for s in ('','3')]

if __name__=='__main__':
    already = 0
    primes=[p for p in range(7,100) if prime(p)]
    for p,q in combinations(primes,2):
        w=int(str(p)+str(q))
        if prime(w) or prime(int('3'+str(w))):
            continue
        lo,hi=rules(p,q)
        for parts,v,ok in hi:
            if not ok or not parts[0].startswith('3') or parts[0]=='3' or any(x[2] for x in lo):
                continue
            print(p,q,w,parts,v,lo)
            already+=1
            break
        if already==8:
            break

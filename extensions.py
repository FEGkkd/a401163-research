from search import *
from itertools import islice
rows=json.load(open('paths.json'))
def shortlist(x):
    if x>=2**64: return
    w=str(x)
    for s in splits(w,lambda a:a<=10**7):
        if all(prime(a) for a in s): continue
        y=int(''.join(str(p) for a in s for p in factors(a)))
        if y<2**64:
            yield [x,s,y]

def recover(p):
    m,s=next(iter(edges(p).items()))
    frontier=[[[p,s,m]]]
    for _ in range(3):
        nxt={}
        for path in frontier:
            for step in shortlist(path[-1][-1]):
                y=step[-1]
                if prime(y): return path+[step]
                nxt.setdefault(y,path+[step])
        frontier=[nxt[y] for y in sorted(nxt)[:15]]
    return None

recovered=[]
for p,path in rows:
    if path is None:
        path=recover(p)
    recovered.append((p,path))
json.dump(recovered,open('witnesses.json','w'))
print('witness lengths',Counter(len(path or []) for _,path in recovered))
for p,path in recovered:
    if path:
        assert prime(p)
        x=p
        for a,s,b in path:
            assert a==x and ''.join(map(str,s))==str(a) and min(s)>=2
            assert any(not prime(t) for t in s)
            assert ''.join(str(f) for t in s for f in factors(t))==str(b)
            x=b
        assert prime(x)

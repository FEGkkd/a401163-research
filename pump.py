from search import *
from itertools import product
tokens=[2,3,5,7,11,13,17,19,23,29,31,37]
def tilings(x): return splits(str(x),prime)
def once(w):
    for s in splits(w,lambda v:True):
        if any(not prime(v) for v in s):
            yield tuple(p for v in s for p in factors(v))
pumps=[]
for k in (2,3):
    for a in product(tokens,repeat=k):
        x=''.join(map(str,a))
        for out in once(x):
            occ=[i for i in range(len(out)-k+1) if out[i:i+k]==a]
            if occ and len(out)>k:
                pumps.append((a,out,occ))
print('one-step pumps',len(pumps),'duplicating',[z for z in pumps if z[2][-1]-z[2][0]>=len(z[0])][:12])
print(pumps[:25])

from pathlib import Path
from struct import iter_unpack
from collections import defaultdict
words=defaultdict(set)
for _,v,_ in iter_unpack('<IIB',Path('round2/edges8.bin').read_bytes()):
    s=str(v); words[len(s)].add(s)
def comp(s): return ''.join(str(9-int(i)) for i in s)
for l in [3,5,7,2,4,6,8]:
    for u in sorted(words[l]):
        v=comp(u)
        for a in range(1,l):
            e,f=v[:a],v[a:]; r=f+e
            if r not in words[l]:continue
            for h in range(1,min(8-a,8-l+a)+1):
                for c in sorted(words[h]):
                    if (l%2==0 and h%((l&-l))!=0) or str(int(c)-1).__len__()!=h:continue
                    b=str(int(c)-1); C=b+e; E=f+comp(b)
                    if C in words[len(C)] and E in words[len(E)]:
                        print('MATCH',l,h,u,c,e,f,r,C,E,flush=True);raise SystemExit
print('no match')

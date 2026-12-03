"""Search for a small local multiplication-by-three certificate from pure 333."""
from collections import deque
from functools import lru_cache
from pathlib import Path
import argparse
import json
import math
import struct


@lru_cache(maxsize=None)
def image(n):
    out = []
    a, f = n, 2
    while f*f <= a:
        while a % f == 0:
            out.append(f)
            a //= f
        f = 3 if f == 2 else f+2
    if a > 1:
        out.append(a)
    return ''.join(map(str,out)), len(out)>1


def moves(n, limit):
    s = str(n)
    def split(i, out, changed, mask):
        if i == len(s):
            if changed:
                yield int(out), mask
            return
        if s[i] == '0':
            return
        for j in range(i+1,len(s)+1):
            a = int(s[i:j])
            if a < 2:
                continue
            w, comp = image(a)
            if len(out)+len(w)+len(s)-j <= limit:
                yield from split(j,out+w,changed or comp,mask | (1<<(j-1)))
    yield from split(0,'',False,0)


def path(tree,v):
    out = []
    while v in tree and tree[v] is not None:
        u,m=tree[v]
        out.append([u,m,v])
        v=u
    return list(reversed(out))


def find_pair():
    queue=deque([333])
    tree={333:None}
    while queue:
        u=queue.popleft()
        for v,m in moves(u,7):
            if v in tree:
                continue
            tree[v]=(u,m)
            queue.append(v)
            for a,b in [(v,3*v),(v//3,v)]:
                if b==3*a and a in tree and b in tree and len(str(a))==len(str(b)):
                    return {str(a):path(tree,a),str(b):path(tree,b)}
    raise ValueError('No pair in this local search')


def check_pair(data):
    for end,edges in data.items():
        start=333
        for u,m,v in edges:
            assert start==u and (v,m) in moves(u,7)
            start=v
        assert start==int(end)
    a,b=sorted(map(int,data))
    assert b==3*a and len(str(b))==len(str(a))


def alphabet(index):
    D={n for _,n,_ in struct.iter_unpack('<IIB',index.read_bytes()) if n>=10**7}
    assert len(D)==1340594
    E=sorted(n for n in D if 3*n in D)
    g=0
    for n in E:
        g=math.gcd(g,n-E[0])
    print('D ∩ 3^(-1)D',len(E),'gcd differences',g,'first letters',E[:6])


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--index',type=Path)
    args=parser.parse_args()
    data=find_pair()
    check_pair(data)
    print(json.dumps(data,separators=(',',':')))
    if args.index:
        alphabet(args.index)

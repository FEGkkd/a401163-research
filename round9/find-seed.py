"""Search for one short local prefix certificate from the composite word 333."""
import sys
from collections import deque
from pathlib import Path
from math import prod
sys.path.insert(0, str(Path(__file__).resolve().parents[1]/'round7'))
from dilation import moves, path

def sufficient(v):
    s=str(v)
    if not s.startswith('2') or len(s)<3 or s[1]=='0':
        return False
    u=int(s[1:])
    return u%2==1 and (u%81==0 or s[1:].startswith('3333'))

if __name__=='__main__':
    root=333
    tree={root:None}
    queue=deque([root])
    while queue:
        u=queue.popleft()
        for v,mask in moves(u,7):
            if v in tree:
                continue
            tree[v]=(u,mask)
            if sufficient(v):
                print(path(tree,v))
                raise SystemExit
            queue.append(v)
    raise RuntimeError('no local certificate')

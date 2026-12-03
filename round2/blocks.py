from collections import deque, defaultdict
from functools import cache
from pathlib import Path
from math import log10
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from search import edges
# Truncate by representation length. Strict growth makes this exact for isolated all-7 sources.
L=int(sys.argv[1])
parents={int('7'*n):None for n in range(1,L+1)}
queue=deque(parents)
copies=[]
while queue:
    x=queue.popleft()
    for y,s in edges(x).items():
        if y>=10**L:continue
        if y not in parents:
            parents[y]=(x,s)
            queue.append(y)
        if str(y).count('333')>=2:
            copies.append((x,s,y))
words=sorted(map(str,parents),key=lambda s:(len(s),s))
sets={n:set(w for w in words if len(w)==n) for n in range(1,L+1)}
print('length, count, log10(count)/length')
for n,ws in sets.items(): print(n,len(ws),round(log10(len(ws))/n,5))
# A prefix code may mix lengths. For fixed lambda maximize the sum lambda^-length
# by choosing a word at this node OR choosing a code among descendants.
trie={}
for w in words:
    node=trie
    for c in w: node=node.setdefault(c,{})
    node['.']=True
def optimum(node,lamb):
    skip=sum(optimum(child,lamb) for c,child in node.items() if c!='.')/lamb
    return max(float('.' in node),skip)
lo,hi=1.,10.
for _ in range(45):
    mid=(lo+hi)/2
    if optimum(trie,mid)>1:lo=mid
    else:hi=mid
def recover(node,w,scale):
    children=sum(optimum(child,scale) for c,child in node.items() if c!='.')/scale
    if '.' in node and children<=1:return [w]
    return [x for c,n in node.items() if c!='.' for x in recover(n,w+c,scale)]
code=recover(trie,'',lo)
print('code size, growth, exponent',len(code),lo,log10(lo))
print('double-333 examples',copies[:3])
def path(y):
    out=[]
    while parents[y] is not None:
        x,s=parents[y]; out.append((x,s,y)); y=x
    return out[::-1]
print('first containing 333',next(((w,path(int(w))) for w in words if '333' in w),None))
json.dump({w:path(int(w)) for w in code},open(f'round2/code-{L}.json','w'))
json.dump({str(w):p for w,p in parents.items()},open(f'round2/graph-{L}.json','w'))

"""Replay complete one-step frontiers for two local examples, using all cut sets."""
from itertools import combinations
from math import prod
from bridge import factors, prime


def frontier(s):
    images = {}
    for size in range(len(s)):
        for cut in combinations(range(1,len(s)),size):
            endpoints = (0,*cut,len(s))
            tokens = [s[l:r] for l,r in zip(endpoints,endpoints[1:])]
            if any(x.startswith('0') or int(x)<2 for x in tokens):
                continue
            rows = [factors(int(x)) for x in tokens]
            assert all(prod(row)==int(w) and all(prime(p) for p in row)
                       for row,w in zip(rows,tokens))
            if max(map(len,rows))==1:
                continue
            images['|'.join(tokens)] = int(''.join(str(p) for row in rows for p in row))
    return images


if __name__=='__main__':
    expected = {
        '711': {'711': 3379},
        '713': {'713': 2331},
        '3713': {'3713': 4779, '3|713': 32331, '371|3': 7533}
    }
    for s,m in expected.items():
        all_edges=frontier(s)
        assert m==all_edges and all(not prime(v) for v in all_edges.values())
        print(s,all_edges)
    assert frontier('3711')['3711']==31237 and prime(31237)
    print('3711 -> 31237 prime')

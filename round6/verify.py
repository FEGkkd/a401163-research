"""Replay only the twin macros, check the polynomial identities and small Fourier witness."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json

here = Path(__file__).resolve().parent


def factors(n):
    d, out = 2, []
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        out.append(n)
    return out


def replay(u, mask):
    digits = str(u)
    assert mask.bit_length() == len(digits)
    start, change, output = 0, False, []
    for pos in range(len(digits)):
        if mask & (1 << pos):
            part = digits[start:pos+1]
            assert part[0] != "0" and int(part) >= 2
            fs = factors(int(part))
            change |= len(fs) > 1
            output.extend(fs)
            start = pos+1
    assert change
    return int(''.join(map(str, output)))


paths = json.loads((here/'Twin.json').read_text())
assert set(paths) == {"335511", "335513"}
unique = set()
for target, edges in paths.items():
    x = 777
    for u, m, v in edges:
        assert u == x and replay(u, m) == v
        unique.add((u, m, v))
        x = v
    assert x == int(target)
assert len(unique) == 9
print('two paths, nine distinct original Step edges')

J = [234,252,273,301,315,321,325,331,333,336,370,373,424,427,433,477,533,536,552,564,
     565,574,579,591,616,617,655,657,678,713,714,721,754,757,763,764,774,782,791,797]
e = sum(v*v for v in Counter((x+y)%1000 for x in J for y in J).values())
assert len(set(J)) == 40 and e == 5576
Q, M = 10**8, 1340594
assert (Q*Q*len(J)**3)**5 > Q**3 * (M*M*e)**5
assert Fraction(36,100) / Fraction(84,1000) == Fraction(30,7)
assert 12*Fraction(84,1000) > 1
print('energy=5576, transfer exponent > 3/10, sieve margins verified exactly')

def mul(a, b):
    out = Counter()
    for i, u in a.items():
        for j, v in b.items():
            out[i+j] += u*v
    return {i: c for i,c in out.items() if c}


f44 = {2*i: (-1)**i for i in range(11)}
f132 = {i: 1 for i in [40,38,28,26,14,12,2,0]}
f132.update({i: -1 for i in [34,32,22,20,18,8,6]})
f396 = {3*i: c for i,c in f132.items()}
assert mul(mul(mul({18: 1, 0: 1}, f44), f132), f396) == {198: 1, 0: 1}
assert mul({1:1, 0:1}, {i:(-1)**i for i in range(11)}) == {11:1, 0:1}
print('base-18 and base-11 polynomial identities verified over the integers')

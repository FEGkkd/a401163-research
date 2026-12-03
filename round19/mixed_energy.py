"""Certify the exact block energies and rational polytope estimates in Mixed-energy.md."""

from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from struct import iter_unpack
from zipfile import ZipFile
import sys


def block_energies(path):
    with ZipFile(path) as archive:
        raw = archive.read("round2/edges8.bin")
    assert sha256(raw).hexdigest() == "1c46cc263f643e623826f713cd87dd6c0733ded61090584ee481992a7a1c111f"
    digits = [d for _, d, _ in iter_unpack("<IIB", raw) if d >= 10**7]
    assert len(digits) == len(set(digits)) == 1_340_594 and max(digits) < 10**8
    assert 10**(8*7659) < len(digits)**10000
    for p, energy, numerator in ((2, 14762666920, 8659), (5, 7915426, 9578)):
        counts = Counter(d % (p**8) for d in digits)
        assert sum(v*v for v in counts.values()) == energy
        assert energy**10000 * (p**8)**numerator < len(digits)**20000
        print(f"modulo {p}^8, squared occupancy sum = {energy}")


L2, L5 = F(30103, 100000), F(69897, 100000)
ALPHA, R2, R5 = F(".7659"), F(".8659"), F(".9578")
DENSITY, DELTA = F("2.4001"), F(".00201")
SLACK = F(".00001")


def energy(x, y):
    return ALPHA*min(x, y) + R2*L2*max(0, x-y) + R5*L5*max(0, y-x)


def cut(poly, a, b, c):
    """Intersect a convex polygon with ax+by <= c, by exact boundary crossings."""
    if not poly:
        return []
    points = []
    for start, end in zip(poly, poly[1:] + poly[:1]):
        x, y = start
        u, v = end
        f, g = a*x+b*y-c, a*u+b*v-c
        if f <= 0:
            points.append(start)
        if f*g < 0:
            t = f/(f-g)
            points.append((x+t*(u-x), y+t*(v-y)))
    return list(dict.fromkeys(points))


def check_vertices(vertices):
    lower, upper = F(0), F(1, 2)
    data = []
    for x, y in vertices:
        s = L2*x+L5*y
        t = max(x, y)/2
        u, v = max(0, x-t), max(0, y-t)
        gain = energy(u, v) - (L2*u+L5*v)/2
        variance = s-energy(x, y)
        slope = DENSITY*(s+DELTA)
        assert 1 < slope < 2
        upper = min(upper, (gain-SLACK)/(slope-1))
        lower = max(lower, (variance+DELTA+2*SLACK)/(2-slope))
        assert -F(1, 2) + s - energy(x, y)/2 + DELTA <= -SLACK
        data.append((slope, gain, variance))
    assert lower <= upper, (vertices, float(lower), float(upper))
    r = (lower+upper)/2
    return max(max((slope-1)*r-gain, -r+(variance+DELTA+slope*r)/2)
               for slope, gain, variance in data)


def certify():
    # Verify the decimal logs from the convergent series 2 atanh(z) for log(n).
    def log_bounds(n):
        z = F(n-1, n+1)
        terms = 60
        value = 2*sum(z**(2*i+1)/(2*i+1) for i in range(terms))
        tail = 2*z**(2*terms+1)/((2*terms+1)*(1-z*z))
        return value, value+tail
    l2, u2 = log_bounds(2)
    l10, u10 = log_bounds(10)
    assert L2-F(1, 10**7) < l2/u10 <= u2/l10 < L2+F(1, 10**7)

    # The four sectors are delimited by y=x/2, y=x, and y=2x.
    sectors = [[(-1, 2, 0)], [(1, -2, 0), (-1, 1, 0)],
               [(1, -1, 0), (-2, 1, 0)], [(2, -1, 0)]]
    square = [(F(0), F(0)), (F(1), F(0)), (F(1), F(1)), (F(0), F(1))]
    high_zero_worst = -1
    for sector in sectors:
        vertices = cut(square, -L2, -L5, -F(".52999"))
        for half_plane in sector:
            vertices = cut(vertices, *half_plane)
        for x, y in vertices:
            s = L2*x+L5*y
            u, v = max(0, x-max(x, y)/2), max(0, y-max(x, y)/2)
            gain = energy(u, v)-(L2*u+L5*v)/2
            for r in (F(0), F(".094")):
                high_zero_worst = max(high_zero_worst, (DENSITY*(s+DELTA)-1)*r-gain)
    assert high_zero_worst <= -F(".00088")
    print(f"real part >= .906: greatest exponent = {float(high_zero_worst):.9f}")
    tests = [("total conductor", L2, L5, F(".53001")),
             ("2-part", L2, 0, F(".02801")), ("5-part", 0, L5, F(".24001"))]
    for name, a, b, top in tests:
        worst, count = -1, 0
        for i, j in product(range(25), repeat=2):
            x, y = F(i, 25), F(j, 25)
            dx = F(1, 25)
            box = [(x, y), (x+dx, y), (x+dx, y+dx), (x, y+dx)]
            common = cut(cut(box, -L2, -L5, -F(".48999")), a, b, top)
            if not common:
                continue
            for sector in sectors:
                vertices = common
                for half_plane in sector:
                    vertices = cut(vertices, *half_plane)
                if vertices:
                    worst = max(worst, check_vertices(vertices))
                    count += 1
        assert count and worst <= -SLACK
        print(f"{name}: {count} polygons; greatest right-half exponent = {float(worst):.9f}")


if __name__ == "__main__":
    block_energies(Path(sys.argv[1]))
    certify()

"""Rational check for the 60% genuine-bottom prime count in New-density.md."""

from fractions import Fraction as F
from itertools import product

from mixed_energy import DELTA, L2, L5, cut, energy


BREAK = F(7, 30)
MARGIN = F(".000005")


def vertex_data(x, y):
    s = L2*x + L5*y
    u, v = max(0, x-max(x, y)/2), max(0, y-max(x, y)/2)
    gain = energy(u, v) - (L2*u + L5*v)/2
    return s, gain, s-energy(x, y)


def exponents(data, r):
    s, gain, variance = data
    density = min(3*r/(2-3*r), F(30, 13)*r)
    exponent = (s+DELTA)*density
    return exponent-r-gain, -r+(variance+DELTA+exponent)/2


def certify(lower, upper):
    sectors = [[(-1, 2, 0)], [(1, -2, 0), (-1, 1, 0)],
               [(1, -1, 0), (-2, 1, 0)], [(2, -1, 0)]]
    worst, count = -1, 0
    switch_values = set()
    for i, j in product(range(25), repeat=2):
        x, y, width = F(i, 25), F(j, 25), F(1, 25)
        box = [(x, y), (x+width, y), (x+width, y+width), (x, y+width)]
        common = cut(cut(box, -L2, -L5, -lower), L2, L5, upper)
        if not common:
            continue
        for sector in sectors:
            polygon = common
            for plane in sector:
                polygon = cut(polygon, *plane)
            if not polygon:
                continue
            vertices = [vertex_data(x, y) for x, y in polygon]
            corner = max(max(exponents(data, F(0))[0], exponents(data, BREAK)[1])
                         for data in vertices)
            assert corner <= -MARGIN
            for s, _, variance in vertices:
                assert (s+DELTA)*F(15, 13) < 1
                assert -F(".49") + (s+variance)/2 + DELTA < -F(".1")
            candidates = (F(step, 1000) for step in range(175, 225))
            at_switch, switch = min(
                (max(max(exponents(data, r)) for data in vertices), r) for r in candidates
            )
            assert at_switch <= -MARGIN, polygon
            worst = max(worst, corner, at_switch)
            count += 1
            switch_values.add(switch)
    assert count and worst <= -MARGIN
    print(f"{float(lower):.5f} to {float(upper):.5f}: {count} polygons, greatest exponent {float(worst):.10f}")
    print(f"switch interval {float(min(switch_values)):.3f} through {float(max(switch_values)):.3f}")


if __name__ == "__main__":
    certify(F(".39999"), F(".53001"))
    certify(F(".52999"), F(".60001"))

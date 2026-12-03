"""Exact exponents for the logarithmic-height quadratic-twist witness."""
from fractions import Fraction
import sys

sys.dont_write_bytecode = True
from mixed_energy import ALPHA, DENSITY, L2, L5, cut, energy


def coefficient(x, y):
    split = max(x, y) / 2
    low_2 = max(0, x - split)
    low_5 = max(0, y - split)
    return energy(low_2, low_5) - (L2 * low_2 + L5 * low_5) / 2


def check_character_threshold():
    number = Fraction
    square = [(number(0), number(0)), (number(1), number(0)),
              (number(1), number(1)), (number(0), number(1))]
    sectors = [[(-1, 2, 0)], [(1, -2, 0), (-1, 1, 0)],
               [(1, -1, 0), (-2, 1, 0)], [(2, -1, 0)]]
    rounding = number(".000001")
    worst = number(-1)
    for sector in sectors:
        region = cut(square, -L2, -L5, -number(".52999"))
        for boundary in sector:
            region = cut(region, *boundary)
        for j in range(529, 1001):
            points = cut(region, L2, L5, number(j + 1, 1000))
            points = cut(points, -L2, -L5, -number(j, 1000))
            if not points:
                continue
            s_max = max(L2 * x + L5 * y for x, y in points) + rounding
            gain_min = min(coefficient(x, y) for x, y in points) - rounding
            r_max = max(0, number(".152") - gain_min)
            assert DENSITY * s_max > 1
            worst = max(worst, (DENSITY * s_max - 1) * r_max - gain_min)
    assert worst < number("-.00048")
    print(f"per-character deletion: {worst} ({float(worst):.9g})")


def main():
    number = Fraction
    left = number(".401") - 1 + (1 - ALPHA) / 2 + DENSITY * number(".401") / 2
    assert left < number("-.00072")
    print(f"left strip: {left} ({float(left):.9g})")
    check_character_threshold()
    assert number(99798117, 10**8 - 1) < number(".9980")
    assert 1 - number(333, 334) * (1 - number(".9981")) < number(".999")
    assert tuple((1 if a % 4 == 1 else -1, 1 if a % 5 in (1, 4) else -1)
                 for a in (335511, 335513)) == ((-1, 1), (1, -1))


if __name__ == "__main__":
    main()

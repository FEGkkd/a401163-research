"""Verify the strict exponent inequalities for the genuine prime spectrum."""
from fractions import Fraction as F

ALPHA = F("0.7659")
DENSITY = F("2.4001")
HEIGHT = F("0.00201")


def check(label, exponents, ceiling):
    worst = max(exponents)
    assert worst < F(ceiling), (label, worst)
    print(f"{label}: max {worst} < {ceiling}")


def infinity_bound(s, r, e):
    return (DENSITY * (s + HEIGHT) - 1) * r - (ALPHA - F("0.5")) * e


def l2_bound(s, r):
    return -r + (1 - ALPHA) * s / 2 + (HEIGHT + DENSITY * (s + HEIGHT) * r) / 2


def conductor_bound(s):
    return max(3 * s / 13, s - F("0.5"))


def grid(values):
    return [F(v) for v in values.split()]


def main():
    check("small conductors, supremum", (infinity_bound(s, r, conductor_bound(s))
          for s in grid(".4 .49") for r in grid("0 .15")), "-.0029")
    check("small conductors, second moment", (l2_bound(s, r)
          for s in grid(".4 .49") for r in grid(".15 .5")), "-.0030")
    check("right strip", (infinity_bound(s, r, conductor_bound(s))
          for s in grid(".49 .65 1") for r in grid("0 .065")), "-.0031")
    check("left strip, reflected", [F(".4") - 1 + (1-ALPHA) / 2 +
          (HEIGHT + DENSITY * (1 + HEIGHT) * F(".4")) / 2], "-.00095")
    check("well-balanced conductor, supremum", (infinity_bound(s, r, F(".47")*s)
          for s in grid(".49 .55") for r in grid("0 .2")), "-.002")
    check("well-balanced conductor, second moment", (l2_bound(s, r)
          for s in grid(".49 .55") for r in grid(".2 .5")), "-.002")
    assert F(".5") - F(".998")*ALPHA < F("-.26")


if __name__ == "__main__":
    main()

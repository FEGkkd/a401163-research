"""Find and verify a Fourier-norm witness in the archived eight-digit alphabet."""
from array import array
from collections import Counter, defaultdict
from math import log
from pathlib import Path
import argparse
import struct

Q = 10**8
M = 1340594
R = 1000
STRIDE = Q // R


def energy(points):
    sums = Counter((a+b) % R for a in points for b in points)
    return sum(n*n for n in sums.values())


def audit(index):
    cells = defaultdict(lambda: array("H"))
    for _, n, _ in struct.iter_unpack("<IIB", index.read_bytes()):
        if n >= Q//10:
            j, b = divmod(n, STRIDE)
            cells[b].append(j)
    assert sum(map(len, cells.values())) == M
    for b, cell in sorted(cells.items()):
        t = len(cell)
        if not 28 <= t <= 60:
            continue
        points = sorted(cell)
        assert len(set(points)) == t
        e = energy(points)
        # Q/M * sqrt(t^3/e) > Q^(3/10) checked with integer arithmetic.
        if (Q*Q*t**3)**5 <= Q**3 * (M*M*e)**5:
            continue
        print("b", b, "r", R, "t", t, "energy", e)
        print("j", *points)
        lam = (Q/M)*(t**3/e)**0.5
        print("transfer lower bound", lam, "exponent", log(lam,Q))
        return
    raise RuntimeError("no slice above the threshold")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index", type=Path)
    audit(parser.parse_args().index)

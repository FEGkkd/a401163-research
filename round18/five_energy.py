"""Verify the 5-adic collision count and the conductor exclusion margins."""

import argparse
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from pathlib import Path
from struct import iter_unpack
from zipfile import ZipFile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="existing round-two ZIP or edges8.bin")
    path = parser.parse_args().certificate
    if path.suffix.lower() == ".zip":
        with ZipFile(path) as archive:
            packed = archive.read("round2/edges8.bin")
    else:
        packed = path.read_bytes()
    digest = "1c46cc263f643e623826f713cd87dd6c0733ded61090584ee481992a7a1c111f"
    assert sha256(packed).hexdigest() == digest
    digits = [child for _, child, _ in iter_unpack("<IIB", packed) if child >= 10**7]
    assert len(digits) == len(set(digits)) == 1_340_594 and max(digits) < 10**8
    modulus = 5**8
    counts = Counter(digit % modulus for digit in digits)
    energy = sum(n*n for n in counts.values())
    assert max(counts.values()) == 19 and energy == 7_915_426
    assert 19**1000 * modulus**867 < len(digits)**1000
    assert energy**1000 * modulus**957 < len(digits)**2000
    print(f"modulus={modulus}, maximum=19, sum of squares={energy}")

    density = F(24001, 10000)
    delta = F(201, 100000)
    eta, rho = F(867, 1000), F(957, 1000)
    cutoff = F(1, 5)
    eta_interval = (F(489, 1000), F(699, 1000))
    two_interval = (F(0), F(1, 1000))
    sup_exponents = []
    cauchy_exponents = []
    left_exponents = []
    for v, u in product(eta_interval, two_interval):
        s = v + u
        for r in (0, cutoff):
            sup_exponents.append((density*(s+delta)-1)*r-(eta+rho-1)*v/4)
        for r in (cutoff, F(1, 2)):
            cauchy_exponents.append(-r + (u+(1-rho)*v)/2 + (delta+density*(s+delta)*r)/2)
        left_exponents.append(-F(1, 2)+u+(1-rho/2)*v+delta)
    for name, exponents, margin in (
        ("sup", sup_exponents, F(6, 1000)),
        ("Cauchy", cauchy_exponents, F(14, 1000)),
        ("left", left_exponents, F(12, 100)),
    ):
        largest = max(exponents)
        assert largest < -margin
        print(f"{name}: largest corner exponent = {largest} ({float(largest):.8f})")


if __name__ == "__main__":
    main()

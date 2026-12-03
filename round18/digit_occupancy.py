"""Check a histogram of the existing round-two certificate, without searching paths."""

import argparse
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from struct import iter_unpack
from zipfile import ZipFile


Q = 10**8
SIZE = 1_340_594
MEMBER = "round2/edges8.bin"
MEMBER_SHA256 = "1c46cc263f643e623826f713cd87dd6c0733ded61090584ee481992a7a1c111f"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path, help="round-two results ZIP or edges8.bin")
    path = parser.parse_args().certificate
    if path.suffix.lower() == ".zip":
        with ZipFile(path) as archive:
            packed = archive.read(MEMBER)
    else:
        packed = path.read_bytes()
    assert sha256(packed).hexdigest() == MEMBER_SHA256, "unexpected edge certificate"
    digits = [child for _, child, _ in iter_unpack("<IIB", packed) if child >= 10**7]
    assert len(digits) == len(set(digits)) == SIZE and max(digits) < Q
    assert SIZE**10_000 > Q**7659 and SIZE**100 < Q**77
    for modulus, expected in ((2**8, 13_503), (5**8, 19)):
        counts = Counter(digit % modulus for digit in digits)
        maximum = max(counts.values())
        assert maximum == expected
        assert maximum**100 * modulus**77 < SIZE**100
        example = min(r for r, n in counts.items() if n == maximum)
        print(f"modulus={modulus}, maximum={maximum}, attaining residue={example}")
    print(f"modulus={Q}, maximum=1, digit count={SIZE}, 0.7659 < alpha < 0.77")

    # Verify the worst-case zero-density exponents without floating-point arithmetic.
    alpha = Fraction(7659, 10_000)
    upper = Fraction(56, 100)
    lower = Fraction(40, 100)
    height = Fraction(201, 100_000)
    density = Fraction(24_001, 10_000)
    split = Fraction(5, 24)
    power_bound = -Fraction(12, 10_000)
    for s in (lower, upper):
        for r in (0, split):
            exponent = (density * (s + height) - 1) * r - (alpha - Fraction(1, 2)) * (s - upper/2)
            assert exponent < power_bound
        for r in (split, Fraction(1, 2)):
            exponent = -r + (1 - alpha) * s/2 + (height + density * (s + height) * r)/2
            assert exponent < power_bound
    print("all density-bound corners < -0.0012")


if __name__ == "__main__":
    main()

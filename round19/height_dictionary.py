"""Check the digit range used by the flat and gap probes against the original certificate."""

from fractions import Fraction as F
from hashlib import sha256
from pathlib import Path
import sys
from struct import iter_unpack
from zipfile import ZipFile


def main():
    root = Path(__file__).resolve().parents[1]
    archive_path = Path(sys.argv[1]) if len(sys.argv) > 1 else root / 'A401163-round2' / 'A401163-round2-results.zip'
    with ZipFile(archive_path) as archive:
        packed = archive.read('round2/edges8.bin')
    assert sha256(packed).hexdigest() == '1c46cc263f643e623826f713cd87dd6c0733ded61090584ee481992a7a1c111f'
    digits = {child for _, child, _ in iter_unpack('<IIB', packed) if child >= 10**7}
    assert len(digits) == 1_340_594
    assert (min(digits), max(digits)) == (10_092_753, 99_798_117)
    radix = 10**8
    assert min(digits) * 10 >= radix
    assert max(digits) * 1000 < 999 * (radix - 1)
    print(f'{len(digits):,} genuine digits, from {min(digits):,} to {max(digits):,}')
    print('Every normalized nonempty genuine tail lies in [0.1, 0.999].')

    # These are the five outer vertices of the mixed-energy angular sectors.
    # The two logs have absolute error < 1e-7, checked in mixed_energy.py.
    from mixed_energy import DENSITY, L2, L5, energy
    points = ((1, 0), (1, F(1, 2)), (1, 1), (F(1, 2), 1), (0, 1))
    for x, y in points:
        x, y = F(x), F(y)
        t = max(x, y) / 2
        u, v = max(0, x - t), max(0, y - t)
        gain = energy(u, v) - (L2*u + L5*v) / 2
        s = L2*x + L5*y
        assert gain / s > F('.08465') + F('0.000001')
        assert gain - F('.2227')*s > -F('.08980') + F('0.000001')
    s, z = F('.65'), F('.152')
    slope = DENSITY*s - 1
    assert z - 2*F('.0845')*s > 0
    assert z + F('.09') - 2*F('.2227')*s < 0
    assert slope*z - DENSITY*s*(F('.0845')*s) < -F('.00055')
    assert slope*z - DENSITY*s*(F('.2227')*s - F('.09')) < -F('.00029')
    print('Positive-character count: five sector vertices and both density margins verified.')


if __name__ == '__main__':
    main()

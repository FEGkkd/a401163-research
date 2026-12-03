"""Recount each carry using output letters and inverse multiplication."""
import argparse
from hashlib import sha256
from math import gcd
from pathlib import Path
from struct import iter_unpack


def verify(path):
    buf = path.read_bytes()
    print('SHA256 of the reused round-two index:', sha256(buf).hexdigest())
    q = 10**8
    present = bytearray(q)
    letters = []
    for parent, word, mask in iter_unpack('<IIB', buf):
        if word >= q//10:
            assert not present[word] and w_is_unit(word)
            letters.append(word)
            present[word] = 1
    assert len(letters) == 1340594
    rows = [[0]*3 for _ in range(3)]
    g = 0
    base = None
    for e in letters:
        for carry_out in (0, 1, 2):
            value = q*carry_out + e
            d, carry_in = divmod(value, 3)
            if present[d]:
                rows[carry_in][carry_out] += 1
                if carry_in == carry_out == 0:
                    if base is None:
                        base = d
                    g = gcd(g, d-base)
    assert g == 2
    assert rows == [[11839, 26645, 21218], [0, 0, 0], [7920, 19620, 16192]]
    assert len(letters) > 0 and sum(rows[0][c]*rows[c][0] for c in (0,1,2)) == 308208481
    print('inverse reconstruction verified all nine entries and the difference gcd')


def w_is_unit(word):
    return word % 10 in (1, 3, 7, 9)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index', type=Path)
    verify(parser.parse_args().index)

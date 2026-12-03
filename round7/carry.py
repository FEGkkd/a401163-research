"""Count exact 3-to-1 letter pairs without materializing the length-16 dictionary."""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from struct import iter_unpack


def carry_counts(index):
    radix = 10**8
    letters = {d for _, d, _ in iter_unpack('<IIB', index.read_bytes()) if d >= radix//10}
    assert len(letters) == 1340594 and all(gcd(d, 10) == 1 for d in letters)
    transfer = []
    for carry_in in range(3):
        row = [0, 0, 0]
        for d in letters:
            carry_out, e = divmod(3*d + carry_in, radix)
            if e in letters:
                row[carry_out] += 1
        transfer.append(row)
    independent = [d for d in letters if 3*d in letters]
    diff_gcd = 0
    for d in independent:
        diff_gcd = gcd(diff_gcd, d-independent[0])
    count = sum(transfer[0][i]*transfer[i][0] for i in range(3))
    assert diff_gcd == 2 and transfer[0][0] == 11839
    assert count == 308208481
    print('transfer (incoming rows, outgoing columns):', transfer)
    print('two-letter pairs:', count, 'one-letter gcd of differences:', diff_gcd)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('index', type=Path)
    carry_counts(parser.parse_args().index)

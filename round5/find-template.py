"""Search the archived word index for a complement/rotation identity. No graph expansion."""
import argparse
from collections import defaultdict
from pathlib import Path
from struct import iter_unpack


def complement(word):
    return ''.join(str(9-int(digit)) for digit in word)


def template(index):
    words = defaultdict(set)
    for _, value, _ in iter_unpack('<IIB', index.read_bytes()):
        word = str(value)
        words[len(word)].add(word)
    for size in (3, 5, 7, 2, 4, 6, 8):
        for u in sorted(words[size]):
            comp = complement(u)
            for cut in range(1, size):
                e, f = comp[:cut], comp[cut:]
                if f+e not in words[size]:
                    continue
                for h in range(1, min(8-len(e), 8-len(f))+1):
                    if size % 2 == 0 and h % (size & -size):
                        continue
                    for c in sorted(words[h]):
                        lower = str(int(c)-1)
                        if len(lower) != h:
                            continue
                        s, last = lower+e, f+complement(lower)
                        if s in words[len(s)] and last in words[len(last)]:
                            return u, c, e, f, f+e, s, last
    return None


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('index', type=Path)
    print(template(parser.parse_args().index))

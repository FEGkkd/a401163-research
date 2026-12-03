"""Independently verify the right-end activation and product obstruction."""
from itertools import product
from pathlib import Path
from sys import argv

from verify import factors


def splits(word):
    if not word:
        yield ()
        return
    if word[0] == "0":
        return
    for end in range(1, len(word) + 1):
        segment = int(word[:end])
        if segment >= 2:
            for rest in splits(word[end:]):
                yield (segment,) + rest


def solve(width):
    words = [str(i).zfill(length) for length in range(1, width + 1)
             for i in range(1, 10**length, 2) if i % 5]
    good = {"333": ("seed", "333")}
    while True:
        old = len(good)
        for w in words:
            if w in good:
                continue
            if w[1:] in good:
                good[w] = ("drop", w[1:])
                continue
            for cuts in splits(w):
                fs = [factors(x) for x in cuts]
                if not any(len(block) > 1 for block in fs):
                    continue
                tail = "".join(str(p) for block in fs for p in block)[-width:]
                if tail in good:
                    good[w] = (cuts, tail)
                    break
        if len(good) == old:
            break
    bad = {int(w) for w in words if len(w) == width and w not in good}
    mod = 10**width
    triple = {a*b*c % mod for a,b,c in product(bad, repeat=3)}
    assert 1 in bad and 59 not in triple
    assert (len(bad),len(triple)) == {4:(57,3990),5:(61,23706)}[width]
    print(width, len(bad), len(triple), "59 excluded")
    print("exceptional residues:", sorted(bad))
    if len(argv) > 2:
        # Dictionary insertion order is a topological order for the certificate.
        import json
        Path(argv[2]).write_text(json.dumps(good, separators=(",",":")))


if __name__ == "__main__":
    solve(int(argv[1]) if len(argv) > 1 else 4)

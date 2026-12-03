"""Replay the four selected archived paths. Default needs only the accompanying JSON."""
import argparse
import json
from pathlib import Path
from struct import iter_unpack

WORDS = {7825421: 77, 4578217: 777, 7776217: 777, 45782223: 77}
FILE = Path(__file__).with_name("Cycle.json")


def extract(filename):
    parents = {v: (u, m) for u, v, m in iter_unpack("<IIB", filename.read_bytes())}
    paths = {}
    for target, seed in WORDS.items():
        edges = []
        v = target
        while v != seed:
            u, m = parents[v]
            if not u:
                raise ValueError("unexpected root")
            edges.append([u, m, v])
            v = u
        paths[str(target)] = list(reversed(edges))
    FILE.write_text(json.dumps(paths, separators=(",", ":")) + "\n", encoding="ascii")


def factors(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        fs.append(n)
    return fs


def replay(u, mask):
    s = str(u)
    if mask >> len(s) or not (mask & (1 << (len(s)-1))):
        raise ValueError("invalid cut mask")
    start = 0
    out = []
    composite = False
    for i in range(len(s)):
        if not mask & (1 << i):
            continue
        word = s[start:i+1]
        if word.startswith("0") or int(word) < 2:
            raise ValueError("illegal segment")
        fs = factors(int(word))
        composite |= len(fs) > 1
        out.extend(map(str, fs))
        start = i + 1
    if not composite:
        raise ValueError("no composite segment")
    return int("".join(out))


def verify():
    paths = json.loads(FILE.read_text(encoding="ascii"))
    if set(paths) != set(map(str, WORDS)):
        raise ValueError("wrong endpoints")
    unique = set()
    for target, seed in WORDS.items():
        x = seed
        edges = paths[str(target)]
        for u, m, v in edges:
            if x != u or replay(u, m) != v:
                raise ValueError((x, u, m, v))
            x = v
            unique.add((u, m, v))
        if x != target:
            raise ValueError("wrong final value")
        print(f"{seed} -> {target}: {len(edges)} edges")
    print(f"Verified {len(unique)} distinct legal edges.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extract", type=Path, help="read the old <IIB parent index once")
    args = parser.parse_args()
    if args.extract:
        extract(args.extract)
    verify()

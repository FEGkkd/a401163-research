"""Finite checks used in the pure-three reduction. Uses only trial division."""
from functools import cache
from itertools import product


@cache
def factors(value):
    assert value >= 2
    remaining, divisor, result = value, 2, []
    while divisor * divisor <= remaining:
        while remaining % divisor == 0:
            result.append(divisor)
            remaining //= divisor
        divisor = 3 if divisor == 2 else divisor + 2
    if remaining > 1:
        result.append(remaining)
    return tuple(result)


MACROS = {
    2: ("3|332 3|2|28|3 3|2227|3 3|17131|3 3|3746|3|3 3|2187|3|3|3", 11),
    5: ("33|35 3|1157 31389 3|1046|3 32523|3 3|3|729|3|3", 10),
    7: ("3337 4|7|71 22|7|71 2|11771 2|79|14|9 27|9|27|3|3", 10),
    11: ("3|3|3311 3|371|14|3 375327|3 3331|3901|3 3|3|3|1478|3|3 3|3|3|27|3|9|3|3", 11),
    13: ("33313 74|7|59 2|37759 2|61619 2|43|14|3|3 243|27|3|3", 10),
    17: ("333|17 3|33717 331|123|9 3|3|1341|3|3 3|3|3|3|14|9|3|3 3|3|3|3|27|3|3|3|3", 11),
    19: ("33|319 3|111|129 3|33|73|43 3|3|117343 3|3|2|7|14|3|3 3|3|27|27|3|3", 10),
}
SMALL = {2, 3, 5, 7, 11, 13, 17, 19}


def verify_absorptions():
    for token, (script, final_length) in MACROS.items():
        word = "3" * (4 if token == 11 else 3) + str(token)
        for row in script.split():
            pieces = row.split("|")
            assert "".join(pieces) == word
            assert all(s and s[0] != "0" and int(s) >= 2 for s in pieces)
            images = [factors(int(s)) for s in pieces]
            assert any(len(parts) > 1 for parts in images)
            word = "".join(str(p) for parts in images for p in parts)
        assert word == "3" * final_length
    print("42 absorption edges replayed")


def parse(word):
    """Return (ordinary pieces, possible (a,k) for a*10**k+1)."""
    assert word and word[0] != "0" and word != "1"
    atoms = []
    for char in word:
        if char == "0":
            atoms[-1] += char
        else:
            atoms.append(char)
    result = []
    i = 0
    exceptional = None
    while i < len(atoms):
        piece = atoms[i]
        i += 1
        if piece == "1":
            if i == len(atoms):
                previous = result.pop()
                head = previous.rstrip("0")
                exceptional = int(head), 1 + len(previous) - len(head)
                break
            piece += atoms[i]
            i += 1
        result.append(piece)
    return result, exceptional


def check_parse(word):
    pieces, exceptional = parse(word)
    rest = ""
    if exceptional:
        a, k = exceptional
        rest = str(a * 10**k + 1)
        assert 1 <= a <= 19 and k >= 1
    assert "".join(pieces) + rest == word
    for piece in pieces:
        assert int(piece) >= 2 and 1 <= int(piece.rstrip("0")) <= 19
        assert set(factors(int(piece))) <= SMALL


def verify_endgame():
    primes = {p for a in range(1, 20) for k in range(1, 4)
              for p in factors(a * 10**k + 1)}
    ending_one = sorted(p for p in primes if p % 10 == 1)
    assert (len(primes), len(ending_one)) == (53, 26)
    for p in ending_one:
        prefix = "7" if p == 31 else next(
            "3" * j for j in range(1, 4)
            if factors(int("3" * j + str(p)))[-1] % 10 != 1)
        fs = factors(int(prefix + str(p)))
        assert len(fs) >= 2 and fs[-1] % 10 in {3, 7, 9}
        converted = "".join(str(q) for q in fs)
        assert parse(converted)[1] is None
        check_parse(converted)
        print(p, prefix, "*".join(map(str, fs)))
    return primes


if __name__ == "__main__":
    verify_absorptions()
    verify_endgame()
    for value in range(2, 100000):
        check_parse(str(value))
    for a, k in product(range(1, 20), range(4, 10)):
        r = next(r for r in range(3) if (r + a + 1) % 3 == 0)
        c = int("7" * r + str(a))
        assert c < 10**k and (c * 10**k + 1) % 3 == 0
    print("All bounded cases verified. Parser regression 2..99999 passed.")

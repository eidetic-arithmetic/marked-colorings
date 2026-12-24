"""Check the cube obstruction with two marked columns in paired-thirteen.md."""
from itertools import combinations

from local_thirteen import verify


def choices(size):
    return [frozenset(s) for s in combinations(range(10), size)
            if len({x // 2 for x in s}) == size]


def checker():
    corner = [frozenset(map(int, word)) for word in ("02468", "03468", "02568")]
    first = corner + [frozenset(x ^ 1 for x in s) for s in corner]
    vertices = first + [s for s in choices(5) if s not in first]
    rows = [("f", x, None) for x in vertices]
    rows += [("P", x, None) for size in (4, 3, 2) for x in choices(size)]
    for i in range(2):
        rows += [("V", x, i) for x in choices(4)]
        rows += [("K", x, i) for x in choices(3)]
    assert len(rows) == 552

    def implies(p, q):
        (a, s, i), c = p
        (b, t, j), d = q
        if c != d:
            return False
        if (a, b) == ("f", "P"):
            return not s & t
        if (a, b) == ("P", "P"):
            return t < s
        if (a, b) == ("P", "K"):
            return s == t
        return (a, b) == ("V", "K") and i == j and not s & t

    def valid(clause):
        if clause in ((1,), (10,), (19,)):
            return True
        assert all(1 <= abs(x) <= 8 * len(rows) for x in clause)
        pos = [divmod(x - 1, 8) for x in clause if x > 0]
        neg = [divmod(-x - 1, 8) for x in clause if x < 0]
        if not neg:
            return (len(pos) == 8 and len({r for r, _ in pos}) == 1
                    and pos[0][0] < 32)
        if len(neg) == 1:
            r, c = neg[0]
            if len(pos) == 1:
                h, d = pos[0]
                if implies((rows[r], c), (rows[h], d)):
                    return True
            return (r < 32 and c >= 3 and len(pos) == r
                    and all(h < r and d == c - 1 for h, d in pos))
        if pos:
            if len(pos) != 3 or len(neg) != 3:
                return False
            r, h = pos[0][0], neg[0][0]
            (a, s, i), (b, t, j) = rows[r], rows[h]
            return ((a, b) == ("V", "K") and i == j and not s & t
                    and all(x == r for x, _ in pos) and all(x == h for x, _ in neg)
                    and {c for _, c in pos} == {c for _, c in neg})
        if len(neg) == 4:
            r = neg[0][0]
            return (rows[r][0] == "P" and len(rows[r][1]) == 2
                    and all(x == r for x, _ in neg))
        if len(neg) != 2:
            return False
        (r, c), (h, d) = sorted(neg)
        (a, s, i), (b, t, j) = rows[r], rows[h]
        if a == b == "f":
            return r == h or (c == d and not s & t)
        if c != d:
            return False
        if (a, b) == ("P", "V"):
            return s == t
        return a == b == "V" and i != j and not s & t

    return valid


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify("paired-thirteen", checker())

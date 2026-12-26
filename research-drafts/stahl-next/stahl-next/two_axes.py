"""Matching counts and the last integral obstruction of Two-Axes.md."""
from fractions import Fraction
from itertools import combinations


def table():
    # 0,1 represent a,a'. 10,11 represent b0,b1.
    rows = {}
    for site in combinations(range(12), 5):
        s = set(site)
        code = str((0 in s) + 2 * (1 in s)) + str(len(s & {10, 11}))
        code += ''.join(sorted(str(len(s & {i, i+1})) for i in (2, 4, 6, 8)))
        counts = rows.setdefault(code, [0]*5)
        counts[0] += 1
        for j, pairs in enumerate(("0123456789AB", "0123456879AB",
                                   "0124356879AB", "0213465879AB"), 1):
            assert sorted(pairs) == list("0123456789AB")
            counts[j] += all(not {int(x, 16), int(y, 16)} <= s
                             for x, y in zip(pairs[::2], pairs[1::2]))
    assert len(rows) == 26
    assert [sum(x) for x in zip(*rows.values())] == [792, 192, 192, 192, 192]
    return rows


def main():
    for code, (n, m, a, b, c) in sorted(table().items()):
        weight = 22 + Fraction(48*m - 9*a - 15*b - 24*c, n)
        print('|', code, '|', n, '|', m, '|', a, '|', b, '|', c, '|', weight, '|')
    for u in range(6):
        for v in range(6-u):
            extra = 27*u + Fraction(223*v, 4) - 15*(u*u//4) - Fraction(41*(v*v//4), 2)
            if u + v:
                assert extra > 2
    for j in range(25):
        for t in range(13):
            s = j - 7 - t
            if s >= 0 and 3*j >= 52:
                assert 15*Fraction(3*j-52, 6) > 2


if __name__ == '__main__':
    main()

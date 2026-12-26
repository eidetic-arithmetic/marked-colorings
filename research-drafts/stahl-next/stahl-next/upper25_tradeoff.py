"""Exterior rank to class-size bounds, at rank five."""
from math import comb


def extension(n, h, u):
    total = 0
    while u:
        assert h >= 1 and u > 0
        a = h
        while comb(a + 1, h) <= u:
            a += 1
        total += comb(a + n - 9, h + n - 9)
        u -= comb(a, h)
        h -= 1
    return total


def bound(n, t, d):
    if t == 0:
        r = (9 * d + 4) // 5
        return r + extension(n, 4, 126 - r)
    return (2 * d + extension(n, 4 - t, comb(8 - t, 4) - d)
            + extension(n, 3, comb(8 - t, 3) - d))


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    limits = (70, 35, 15, 5, 1)
    for n in range(16, 26):
        for t, maximum in enumerate(limits):
            values = [bound(n, t, d) for d in range(1, maximum + 1)]
            assert values == sorted(values, reverse=True)
        if n in (16, 25):
            for d in (1, 3, 6, 16, 35, 40, 55):
                print(n, d, *(bound(n, t, d) for t, maximum in enumerate(limits)
                              if d <= maximum))
    assert bound(16, 1, 30) == 84


if __name__ == '__main__':
    verify()

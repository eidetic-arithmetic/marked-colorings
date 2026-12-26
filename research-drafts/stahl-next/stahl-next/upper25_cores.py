"""The shorter-trace bound for first failures from 16 through 25."""
from itertools import combinations_with_replacement
from math import comb

from five import forest


def star(m):
    return comb(m - 1, 4)


def hm(m):
    return star(m) - comb(m - 6, 4) + 1


def triangle(m):
    return 3 * comb(m - 3, 3) + comb(m - 3, 2)


def sizes(m, cores):
    return sum(comb(m - t, 5 - t) for t in cores)


def profiles(m, p, w):
    """z empty cores, s singletons and the sorted tuple of larger core sizes."""
    n = m - 9 + p + w
    demand = comb(m, 5) + w * star(m)
    singleton = star(m) - comb(m - 5, 4)
    for z in range(int(p == 5), n + 1):
        for t in range(n - z + 1):
            s = n - z - t
            need = m * (p - 3) + w - s
            if 5 * t < need:
                continue
            remaining = demand - z * hm(m) - s * singleton
            if t * comb(m - 2, 3) < remaining:
                continue
            for cores in combinations_with_replacement(range(2, 6), t):
                if sum(cores) >= need and sizes(m, cores) >= remaining:
                    yield z, s, cores


def reduced(m, w, z, s, cores):
    """Keep all possible weights after paying and deleting singleton cores."""
    for a in range(max(0, w - s), w + 1):
        l = z + len(cores) + 4 - a
        if not 13 <= l <= m:
            continue
        if len(cores) >= a + 5:
            lost = cores[-(a + 5):]
            if forest(*(lost.count(i) for i in (5, 4, 3, 2))):
                continue
        room = z * hm(l) + sizes(l, cores) - comb(l, 5) - a * star(l)
        if room >= 0:
            yield l, a, z, cores, room


def check(row):
    l, a, z, cores, room = row
    k = z - 3
    assert k > 0
    if l == 13:
        assert sizes(12, cores[-5:]) + 9 * k < 42
        assert room < 4 * (hm(l) - triangle(l))
    elif l == 14:
        assert cores[-5:] == (5,) * 5 and k == 3
        assert room < 5 * (hm(l) - 550)
        assert room < 4 * (hm(l) - 516)
    elif l == 16:
        assert cores[-5:] == (5,) * 5 and k == 5
        assert room < 4 * (hm(l) - triangle(l))
        assert all(5 + 4 * (5 - q) + q <= cap
                   for q, cap in enumerate((41, 36, 30, 25, 18, 13)))
    else:
        assert l in (15, 17, 18)
        assert cores[-5:] == (5,) * 5
        non_hm = star(l) - 2 * comb(l - 6, 4) + comb(l - 7, 4) + 2
        assert room < (5 if l == 18 else 4) * (hm(l) - non_hm)
        assert room < 4 * (hm(l) - triangle(l))
        assert 5 + k + (l - 5) < 42


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    patterns = ((4, 4, 4, 4, 4), (2, 4, 5, 5, 5),
                (3, 4, 4, 4, 5), (3, 3, 4, 5, 5))
    rows = set()
    total = 0
    for m in range(12, 24):
        for w in range(1, 10):
            for p in range(5, 10):
                for z, s, cores in profiles(m, p, w):
                    assert p == 5
                    total += 1
                    assert len(cores) >= 5
                    assert any(all(x >= y for x, y in zip(cores[-5:], pat))
                               for pat in patterns)
                    if z >= 4:
                        rows.update(reduced(m, w, z, s, cores))
    for row in sorted(rows):
        check(row)
        print(*row)
    print('Initial profiles', total, 'distinct terminal rows', len(rows))


if __name__ == '__main__':
    verify()

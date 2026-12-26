"""Opposite cores at a deficient four-set, orders 16 through 25."""
from functools import cache
from itertools import combinations
from math import comb

from upper25_cores import forest, hm, profiles, sizes, star, triangle


def hidden(cores, h):
    return len(cores) >= h and forest(*(cores[-h:].count(i)
                                       for i in (5, 4, 3, 2)))


def candidates():
    for m in range(12, 22):
        for w in range(1, 11):
            for z, s, cores in profiles(m, 4, w):
                if not z or cores[-1] > 3:
                    continue
                for a in range(max(0, w - s), w + 1):
                    l = 5 + z + len(cores) - a
                    if not 13 <= l <= m or hidden(cores, 4 + a):
                        continue
                    room = z * hm(l) + sizes(l, cores) - comb(l, 5) - a * star(l)
                    if room >= 0:
                        yield l, a, z, cores, room


def after_payment(a, cores):
    """True if each possible unpaid mass is excluded by the cycle tests."""
    for u in range(1 + int(a >= 3)):
        h = len(cores) - a + u
        if h < 5 + 2 * u and not hidden(cores[:h], 4 + u):
            return False
    return True


@cache
def columns(cores, degrees):
    """All incidence patterns of the ordered exceptional points, modulo columns."""
    if not degrees:
        return (tuple((size, 0) for size in cores),)
    out = set()
    for row in columns(cores, degrees[1:]):
        free = [i for i, (size, mask) in enumerate(row) if mask.bit_count() < size]
        for selected in combinations(free, degrees[0]):
            out.add(tuple(sorted((size, 2 * mask + int(i in selected))
                                 for i, (size, mask) in enumerate(row))))
    return tuple(sorted(out))


def patterns(l, a, cores):
    surplus = sum(cores) - l - a
    assert surplus in (0, 1)
    for b in range(min(1, a // 2) + 1):
        w = (2,) * b + (1,) * (a - 2 * b)
        for i in range(len(w) + 1) if surplus else [-1]:
            degrees = tuple(1 + x + int(j == i) for j, x in enumerate(w))
            if i == len(w):
                degrees += (2,)
            for row in columns(cores, degrees):
                p = len(degrees)
                incidence = []
                for size, mask in row:
                    fill = size - mask.bit_count()
                    incidence.append(mask | (((1 << fill) - 1) << p))
                    p += fill
                assert p == l
                yield w, tuple(incidence)


def bits(mask):
    while mask:
        yield mask & -mask
        mask ^= mask & -mask


def hit(cores, need, matching, used=0, saturated=0, edges=()):
    """Hit need listed cores by a matching or a linear forest."""
    if need <= 0:
        return True
    if len(cores) < need:
        return False
    for x, y in combinations(bits(cores[0]), 2):
        e = x | y
        if e & (used if matching else saturated):
            continue
        if not matching:
            component = x
            for _ in edges:
                for f in edges:
                    if f & component:
                        component |= f
            if y & component:
                continue
        rest = tuple(k for k in cores if k & e != e)
        if hit(rest, need - (len(cores) - len(rest)), matching,
               used | e, saturated | (used & e), edges + (e,)):
            return True
    return hit(cores[1:], need, matching, used, saturated, edges)


def cycle(w, cores):
    if hit(cores, sum(w) + 4, False):
        return True
    for i, x in enumerate(w):
        if not x:
            continue
        for j, k in enumerate(cores):
            if k >> i & 1:
                if cycle(w[:i] + (x - 1,) + w[i+1:], cores[:j] + cores[j+1:]):
                    return True
    return False


def short(l, w, cores):
    for chosen in combinations(range(len(w), l), l - 12):
        deleted = sum(1 << j for j in chosen)
        live = tuple(k for k in cores if not k & deleted)
        if hit(live, l - 8 - (len(cores) - len(live)), True):
            return True
    return False


def check(row):
    l, a, z, cores, room = row
    assert len(cores) >= a + 3
    if len(cores) == a + 3:
        if l <= 14:
            assert z <= 3 + a
        elif l == 15 and a == 3:
            assert cores == (3,) * 6 and sum(cores) == l + a
            assert z == 7 and room < 4 * (hm(l) - triangle(l))
        else:
            assert a == 4 and l in (15, 16, 17)
            non_hm = star(l) - 2 * comb(l - 6, 4) + comb(l - 7, 4) + 2
            assert room < (5 if l == 17 else 4) * (hm(l) - non_hm)
            if l == 17:
                assert room < 4 * (hm(l) - 1343)
    n = 0
    for w, incidence in patterns(l, a, cores):
        n += 1
        if len(cores) > a + 3:
            assert cycle(w, incidence)
        elif l <= 14:
            assert short(l, w, incidence)
        elif a == 4:
            assert hit(incidence, 4, True)
    return n


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    rows = set(candidates())
    assert max(r[1] for r in rows) == 4
    survivors = [r for r in sorted(rows) if not after_payment(r[1], r[3])]
    total = 0
    for row in survivors:
        n = check(row)
        print(*row, n)
        total += n
    print(len(rows), 'initial rows,', len(survivors), 'survivors,', total, 'patterns')


if __name__ == '__main__':
    verify()

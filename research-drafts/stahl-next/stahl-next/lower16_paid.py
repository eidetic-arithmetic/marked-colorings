"""At least one unpaid unit at sixteen. See Lower-Paid.md."""
from collections import Counter
from itertools import combinations_with_replacement as multisets

from five import forest
from lower16_five import LARGE, ROOM, charges, credit
from paired_cycles import options
from thirteen import small
from wide_fourteen import K, SLOPES, force_points


def two_fours(family):
    for v in range(15):
        if family[0] >> v & 1:
            a = family[0] ^ (1 << v)
            common = (1 << 15)-1
            for f in family:
                if f & a != a:
                    common &= f
            if common.bit_count() >= 4:
                return True
    return False


def medium():
    for g in range(27, 288):
        if K(g, 10, 4) > g+525:
            continue
        if g <= 67:
            force_points(g, 525, 0, 1, 15, SLOPES)
            force_points(g, 525, 1, 3, 15, SLOPES)
        else:
            assert g >= 189
    print('prefixes at 854', sum(small(g, 511, 3, 2, 15) for g in range(14, 27)))
    print('prefixes at 840', sum(small(g, 525, 3, 2, 15, also=two_fours)
                                 for g in range(12, 27)))


def mixed():
    """Four positive lists. Check the entries of the two matching tables."""
    # Individual sites, four-sets, triples, pairs.
    special = ((11, 0, 0, 0), (0, 2, 0, 0), (2, 0, 1, 0), (1, 0, 0, 1))
    limits = {
        (0, 0): (41, 36, 30, 25, 18, 13),
        (0, 1): (26, 21, 15, 9, 7, 2),
        (1, 0): (33, 28, 21, 15, 11, 7),
        (1, 1): (17, 12, 7, 2),
        (2, 0): (23, 16, 11, 7, 3),
        (0, 2): (17, 12, 7, 2),  # disjoint pairs
    }
    for count in (1, 2):
        for group in multisets(special, count):
            a, f, t, p = map(sum, zip(*group))
            for q in range(5-count):
                sites, fours = a+4*(4-count)-3*q, f+q
                if fours == 6:
                    sites, fours = sites+8, 5
                assert sites <= limits[t, p][fours], (group, q)


def five():
    for w in range(5, 9):
        count = 0
        for v in multisets(range(7), w+2):
            p, f, _, _, h, q = charges(v)
            if p+429+4*526 > ROOM[0] or h+3*q < 24:
                continue
            if w == 5 and sum(i < 3 for i in v) > 2:
                continue
            count += 1
            if w == 5:
                assert any(f+270+4*330 > ROOM[1]+credit((i,), 1)
                           for i in v if i < 3)
            else:
                assert w == 6 and sum(i >= 3 for i in v) <= 2 and 3 not in v
        print('five classes, weight', w, 'cases', count)


def six_seven():
    price = [r[0] for r in LARGE]
    price[3:4] = [348, 383, 403]
    shapes = (None, (2, 4), (11, 4), (2, 3), (2, 2), (2, 1),
              (3, 3), (4, 3), (12, 3))
    for j in (6, 7):
        for w in range(5, 9):
            passed = Counter()
            for v in multisets(range(9), 7+w-j):
                if sum(price[i] for i in v)+429*j+(166 if j == 6 else 0) > ROOM[0]:
                    continue
                ways = [(h+v.count(0), q, t, p) for h, q, t, p in
                        options(tuple(shapes[i] for i in v if i))]
                if any(forest(*a) for a in ways):
                    passed['schedule'] += 1
                else:
                    assert any(not p+q+t and h <= 12 for h, q, t, p in ways), v
                    passed['sites'] += 1
            print('classes', j, 'weight', w, dict(passed))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    medium()
    mixed()
    five()
    six_seven()

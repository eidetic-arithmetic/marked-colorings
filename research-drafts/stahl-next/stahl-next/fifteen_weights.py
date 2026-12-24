"""The two heaviest weights at fifteen points. See fifteen-weights.md."""
from collections import Counter
from itertools import combinations_with_replacement as multisets, product

from link import profiles, residual_tests, types
from mixed_matchings import LIMITS
from projection import small_charge


# Minimum charge, single sites, quadruples. Separate the cost of a common
# quadruple from a restriction where one further site is possible.
STRICT = ((215, 2, 0), (235, 3, 0), (255, 4, 0), (255, 1, 1))
OTHER = ((180, 2, 0), (200, 4, 0), (200, 0, 1), (255, 1, 1))


def above_triangle(caps):
    T = caps(15)
    rows = types(15, T)
    for (g, t, _), f in rows.items():
        assert g <= 11
        for table in (OTHER, STRICT) if t < 4 else (OTHER,):
            assert any(1001-f >= cost and
                       (g <= a or (k and (t == 4 or (t == 3 and g >= 5 and a))))
                       for cost, a, k in table)
    return T, rows


def initial(caps, h, counts):
    T, rows = above_triangle(caps)
    impossible = residual_tests(15, caps)

    def allowed(n, q, tied, g, t, tri):
        return t != 4 or q >= 2*h+2

    for q in range(4, 17-h):
        for (_, _, _, j, p, r, u, E), _ in profiles(
                15, q, False, T, rows, impossible, h, allowed):
            counts[h, q, 'link'] += 1
            if j <= 1 and u+7*(p+r) < 126:
                continue
            if (j == 2 and u+8*(p+r) < 70) or (j == 3 and E < 42) or (j == 4 and E < 19):
                continue
            counts[h, q, 'losses'] += 1
            assert j >= 2 and q <= 7
            assert (q == 4 or (q == 5 and u >= 3) or
                    (q == 6 and u >= 6) or (q == 7 and u == 9))
            if q == 6 and u == 6:
                assert r >= 3
            # The points off x are units or ordinary, after excluding
            # one double using the three-center rule.
            if r+u <= q+2:
                counts[h, q, 'centers'] += 1
                assert h == 4
                yield q, j, p, r, u, E


def restrict(q, j, p, r, u, E, many):
    # many is the number of positive surplus units outside x.
    if many == 1:
        assert q == 5 and j in (3, 4, 5)
        if j == 5:
            assert (p, r, u) == (4, 0, 6)
            assert 1573+2-123*p-69*(u-2) < j*small_charge(15, 14)
            return 'fourteen'
        return 'matching' if j == 3 else 'cycle'

    assert many == 2
    if j == 3 and q == 5:
        return 'matching'
    for a, b in product(range(r+1), range(u+1)):
        if not 2 <= a+b <= 4:
            continue
        if q == 4 and (b != u or a+b > 4-u):
            continue
        B = 693+10*a+b-63*p-53*(r-a)-34*(u-b)
        if B < j*small_charge(15, 13):
            continue
        assert q == 5 and j == p == 4 and r+u == q+2 and r <= 2
        assert B-(j-1)*small_charge(15, 13) <= 106
        assert E+37*j < 792
    return 'thirteen'


def finish(method, j, p, r, u, forest):
    # There are five unit marks off x. All marked HM exceptions contain x.
    tests = 0
    if method == 'matching' and p == 6:
        assert j == 3 and r == 0
    for A, B in product(multisets(STRICT, p), multisets(OTHER, r)):
        price, sites, quads = map(sum, zip(*(A+B)))
        if price+275*j+125*u > 3003:
            continue
        tests += 1
        if method == 'cycle':
            assert j == 4 and p == 5
            assert (sites+1+9*quads <= 18 or (quads == 1 and sites+1 <= 15)
                    or forest(sites+1, quads, 0, 0))
        elif p == 6:
            assert sites+1 <= LIMITS[0, 0, quads]
        else:
            assert j == 3 and p == 5 and r+u == 7
            hit = min(4, quads)
            assert 6*(sites+2+8*(quads-hit)) <= 10*LIMITS[0, 0, hit]
    return tests


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts, ends = Counter(), Counter()
    checks = 0
    for h in (5, 4):
        for q, j, p, r, u, E in initial(caps, h, counts):
            lower = max(r+u-q, u if q == 4 else 0)
            assert 1 <= lower <= 2
            for many in range(lower, 3):
                method = restrict(q, j, p, r, u, E, many)
                ends[method] += 1
                if method in ('matching', 'cycle'):
                    checks += finish(method, j, p, r, u, forest)
    rows = sorted((h, q, counts[h, q, k], counts[h, q, 'losses'], counts[h, q, 'centers'])
                  for h, q, k in counts if k == 'link')
    assert sum(row[-1] for row in rows) == 21
    print('fifteen, weights four and five, profiles', rows)
    print('fifteen, exits', sorted(ends.items()), 'list checks', checks)


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

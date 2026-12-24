"""The last two counts of small classes at fifteen. See unpaid-fifteen.md."""
from collections import Counter
from functools import cache
from itertools import combinations, permutations, product

from six_units import charges, hits
from two_surpluses import HIDE, add
from two_unpaid import offers


def price(G, L, *points):
    """Large exceptions at U and distinct full choices, with -1 free."""
    return add(L, *(G[i] for i in set(points) if i >= 0))[3:]


def pair(G, L, P, Q):
    n = len(G)
    F, H = (set(x for x in p.points if x < n) for p in (P, Q))
    if not F or not H:
        return False
    triangles = (P.extra == 0)+(Q.extra == 0)
    if triangles == 2:
        if (F & H)-{-1} and len(F | H) > 1:
            return True
        common = set(x for x in P.points if x >= n and x in Q.points)
        if common:
            return len(common) == 2
    for i, k in product(F, H):
        a, q = price(G, L, i, k)
        if triangles == 2:
            if a+6*q <= 17:
                return True
        elif hits(a+P.extra+Q.extra, q, triangles, L[4]):
            return True
    return False


def trio(G, L, D, group):
    if all(not p.extra for p in group) and any(-1 in p.points for p in group):
        for x in D:
            if (all(x in p.points for p in group)
                    and sum(D.intersection(p.points) == {x} for p in group) >= 2):
                assert L[3]+6*L[4] <= 17
                return True
    for i, P in enumerate(group):
        Q, R = group[i-2], group[i-1]
        for x in D.intersection(Q.points, R.points):
            for y in set(P.points)-D:
                # A triangle loses every exception if two vertices disappear.
                left = [p for k, p in enumerate(group) if p.extra or x not in p.points
                        or y not in p.points or (y == -1 and k != i)]
                if len(left) >= 3 or (len(left) == 2 and not any(p.extra for p in left)):
                    continue
                a, q = price(G, L, y)
                if a+sum(p.extra for p in group)+6*q <= 17:
                    return True
    return False


def placements(j, G, L, d, R, budget, m):
    """Enough described classes, up to permutations of the unpaid points."""
    n = len(G)
    D = set(range(n, n+j-5))
    space = R+(d,)*(j-5)
    pool = tuple(offers(n, j-5, space))
    hard, second = (55, 30) if m == 15 else (36, 18)
    maps = [tuple(range(n))+perm+(-1,) for perm in permutations(sorted(D))]

    def canonical(group):
        row = sorted(group)
        return not any(sorted((tuple(sorted(v[x] for x in p.points)), p.extra)
                              for p in group) < row for v in maps)

    @cache
    def reject(p, q):
        return pair(G, L, p, q)

    @cache
    def three(p, q, r):
        return trio(G, L, D, (p, q, r))

    def visit(choices, count, left, rooms, used):
        if left >= count*hard:
            if canonical(used):
                yield used
            return
        for i, p in enumerate(choices):
            cost = second if p.extra == 2 else 0
            if cost*count > left:
                break
            new = list(rooms)
            for x in p.points:
                if x >= 0:
                    new[x] -= p.fee()
            if min(new) < 0 or any(three(p, q, r) for q, r in combinations(used, 2)):
                continue
            keep = tuple(q for q in choices[i:] if not reject(p, q))
            yield from visit(keep, count-1, left-cost, tuple(new), used+(p,))

    yield from visit(pool, j, budget, space, ())


# (individual sites, four-sets, triples, pairs)
TRIANGLE, COMMON, FOUR, ONE, FIVE, TWO = range(6)
OPTIONS = (
    ((0, 0, 0, 1),),
    ((0, 0, 1, 0),),
    ((1, 0, 1, 0), (4, 0, 0, 0)),
    ((1, 0, 1, 0), (1, 1, 0, 0)),
    ((2, 0, 1, 0), (5, 0, 0, 0)),
    ((2, 0, 1, 0), (2, 1, 0, 0)),
)
MENU = ((TRIANGLE,), (COMMON, FOUR, ONE), (FIVE, TWO))


@cache
def splits(kinds):
    return {tuple(map(sum, zip(*row))) for row in product(*(OPTIONS[k] for k in kinds))}


@cache
def cycle(a, q, t, p, forest):
    if forest(a, q, t, p):
        return True
    if t+p == 0:
        return a+3*q <= 23
    if t+p == 1:
        return 16*a+48*q < 264 if p else 40*a+128*q < 792
    if t+p == 2 and p <= 1:
        return 6*a+16*q < 72 if p else 33*a+98*q < 504
    return t == 3 and p == 0 and 6*a+14*q < 56


@cache
def assignment(kinds, a, q, forest):
    return any(cycle(a+h, q+r, t, p, forest) for h, r, t, p in splits(kinds))


def match(a, q, t, p):
    """On twelve, with at most one pair."""
    if t+p <= 2:
        row = HIDE[p, t]
        return a+6*q <= 17 or (q < len(row) and a <= row[q])
    if t == 3 and not p:
        return a+5*q <= 12
    return False


@cache
def full(first, last, prices):
    """Two fixed classes at one unpaid point, one with all choices full."""
    for h, r, t, p in splits(first):
        assert not p
        if last != TRIANGLE:
            (a, q), = prices
            for e, u, v, w in OPTIONS[last]:
                if match(a+h+e, q+r+u, t+v, w):
                    return True
        elif t <= 1:
            if any(match(a+h, q+r, t, 1) for a, q in prices):
                return True
        elif (all(match(a+h, q+r, 1, 1) for a, q in prices)
              and any(a+h+5*(q+r) <= 12 for a, q in prices)):
            return True
    return False


@cache
def four(kinds, a, q, strict):
    if strict and kinds == (COMMON,)*4 and a+4*q <= 9:
        return True
    return any(match(a+h, q+r, t, p) for h, r, t, p in splits(kinds))


def residual(j, G, L, group, strict, stats, forest):
    D = set(range(len(G), len(G)+j-5))
    all_prices = add(*G, L)[3:]
    positions = [[i for i, p in enumerate(group) if x in p.points] for x in D]
    assignments = {tuple(sorted(I)) for I in product(*positions) if len(set(I)) == len(D)}
    fixed = [[i for i in P if group[i].extra] for P in positions]
    doubles = [tuple(P) for P in fixed if len(P) == 2]
    assert all(len(P) <= 2 for P in fixed)
    other = [(i, tuple(price(G, L, x) for x in p.points))
             for i, p in enumerate(group) if D.isdisjoint(p.points)]
    same = [i for i in range(1, len(group)) if group[i] == group[i-1]]
    for kinds in product(*(MENU[p.extra] for p in group)):
        if any(kinds[i] < kinds[i-1] for i in same):
            continue

        def pick(I):
            return tuple(sorted(kinds[i] for i in I))

        if any(assignment(pick(I), *all_prices, forest) for I in assignments):
            stats['assignment'] += 1
        elif any(full(pick(I), kinds[i], prices) for I in doubles for i, prices in other):
            stats['full'] += 1
        elif any(four(pick(I+J), L[3], L[4], strict) for I, J in combinations(doubles, 2)):
            stats['four'] += 1
        else:
            return kinds
    return None


def verify(forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    for j in (8, 9):
        stats = Counter()
        for W, U, V, G, L, b, d, R in charges(j):
            stats['budgets'] += 1
            if next(placements(j, G, L, d, R, b[14], 14), None) is None:
                continue
            stats['off U'] += 1
            for group in placements(j, G, L, d, R, b[15], 15):
                stats['placements'] += 1
                remaining = residual(j, G, L, group, W == 5, stats, forest)
                assert remaining is None, (W, G, L, b, group, remaining)
        assert stats['budgets'] == (219 if j == 8 else 15)
        assert stats['placements'] == (690 if j == 8 else 147)
        print('fifteen, small count', j, sorted(stats.items()))


if __name__ == '__main__':
    from five import forest
    verify(forest)

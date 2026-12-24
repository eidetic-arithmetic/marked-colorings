"""Counting large-class centers at fifteen points. See surplus-fifteen.md."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb as C
from typing import NamedTuple

from fifteen_weights import above_triangle, STRICT
from projection import small_charge


# Costs for HM, other, strict and small. Preserve the original center.
COST = {12: (14, 23, 27, 37), 13: (34, 53, 63, 85),
        14: (69, 103, 123, 163), 15: (125, 180, 215, 275)}
# Charge, individual sites, quadruples. At charge 200 always use the quadruple.
OTHER = ((180, 2, 0), (200, 0, 1))+STRICT[1:]
HIDE = (24, 22, 18, 15, 11, 8)


class Point(NamedTuple):
    weight: int
    hm: int
    other: int
    strict: int

    def count(self):
        return self.hm+self.other+self.strict

    def extra(self):
        return max(0, self.count()-self.weight)

    def fee(self, m=15):
        u, b, d, _ = COST[m]
        return u*self.hm+b*self.other+d*self.strict


def total(Y):
    return Point(*(sum(v[i] for v in Y) for i in range(4)))


def weights(h):
    for a in range(6):
        for b in range(9):
            for c in range(16-a-b):
                if max(3*bool(a), 2*bool(b), bool(c)) != h:
                    continue
                if a+b+c >= 5 and 3*a+2*b+c <= 16:
                    yield a, b, c, 15-a-b-c


@cache
def blocks(n, w, allow_hm, strict):
    """Multisets for a common weight. Split off positive surpluses."""
    points = []
    for k in range(w+3):
        for u in range(k+1 if allow_hm else 1):
            points.append(Point(w, u, 0 if strict else k-u, k-u if strict else 0))
    out = []
    low = sorted((v for v in points if not v.extra()), reverse=True)
    high = sorted((v for v in points if v.extra()), reverse=True)
    for r in range(min(n, 2 if w <= 1 else n)+1):
        for pos in multisets(high, r):
            s = sum(v.extra() for v in pos)
            if s > 2 and (w <= 1 or s > r):
                continue
            for rest in multisets(low, n-r):
                group = tuple(sorted(pos+rest, reverse=True))
                x = total(group)
                out.append((group, s, r, x.count(), x.fee(), x.hm))
    return out


def initial(h):
    for marks in weights(h):
        W = 3*marks[0]+2*marks[1]+marks[2]
        parts = [blocks(n, 3-i, i == 3 or sum(marks[:i+1]) >= 6,
                        i != 3 and sum(marks[:i+1]) < 3)
                 for i, n in enumerate(marks)]
        for a, b, c, d in product(*parts):
            if c[1]+d[1] > 2:
                continue
            s = a[1]+b[1]+c[1]+d[1]
            if s >= 3 and s > a[2]+b[2]+c[2]+d[2]:
                continue
            large = a[3]+b[3]+c[3]+d[3]
            j = 6+W-large
            if j < 2:
                continue
            slack = 3003-275*j-a[4]-b[4]-c[4]-d[4]
            if slack < 0:
                continue
            hm = a[5]+b[5]+c[5]+d[5]
            if j == 2 and hm+8*(large-hm) < 70:
                continue
            Y = a[0]+b[0]+c[0]+d[0]
            if s >= 3 and sum(sorted(v.weight for v in Y if v.extra())[:3]) <= 3:
                continue
            yield Y, j, s, slack


def margin(Y, j, deleted):
    """Available charge over all minima after deleting the indicated centers."""
    m = 15-len(deleted)
    D = total(deleted)
    B = (m-9+len(deleted)-D.extra())*C(m-1, 4)-C(m, 5)
    B += D.hm+(D.other+D.strict)*(m-3)
    B -= total(Y).fee(m)-D.fee(m)+j*COST[m][-1]
    z = sum(v.weight > 0 for v in Y)
    removed = sum(v.weight > 0 for v in deleted)
    lost = 6-z+removed
    if lost > 0:
        u = sum(v.hm for v in Y if v.weight)-sum(v.hm for v in deleted if v.weight)
        B -= u*(C(m-6+lost, 4)-COST[m][0])
        if lost > 1:
            B -= sum(v.hm for v in deleted if v.weight)
    return B


def restrictions(Y, j):
    pos = tuple(v for v in Y if v.extra())
    for r in range(1, 4):
        for I in set(combinations(pos, r)):
            if margin(Y, j, I) < 0:
                return 15-r
    if len(pos) == 1 and pos[0].extra() == 2:
        empty = Point(0, 0, 0, 0)
        assert empty in Y
        if margin(Y, j, pos+(empty,)) < 0:
            return 13


@cache
def lists(x, slack):
    out = set()
    for a, b in product(multisets(OTHER, x.other), multisets(STRICT, x.strict)):
        if not a+b:
            out.add((x.hm, 0))
            continue
        cost, sites, quads = map(sum, zip(*(a+b)))
        if 125*x.hm+cost <= x.fee()+slack:
            out.add((x.hm+sites, quads))
    assert out
    return out


def many(Y, j, s, slack):
    assert s >= 3
    for I in combinations((v for v in Y if v.extra()), 3):
        x = total(I)
        if x.other+x.strict+(x.hm+3)//4 <= 6:
            return 'six'
        if all(q < len(HIDE) and u <= HIDE[q] for u, q in lists(x, slack)):
            return 'matching'
    if j+s == 6 and j == 3 and all(u+4*q <= 41 for u, q in lists(total(Y), slack)):
        return 'squares'


def rows(h, counts):
    for Y, j, s, slack in initial(h):
        counts['input'] += 1
        m = restrictions(Y, j)
        if m:
            counts['order '+str(m)] += 1
            continue
        if s >= 3:
            test = many(Y, j, s, slack)
            if test:
                counts[test] += 1
                continue
        yield Y, j, s, slack


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    _, table = above_triangle(caps)
    for (g, t, _), size in table.items():
        assert any(1001-size >= cost and (g <= a or
                   (q and (t == 4 or (t == 3 and g >= 5 and a))))
                   for cost, a, q in OTHER)
    for m in (12, 13, 14):
        assert COST[m][-1] == small_charge(15, m)
    counts, rest = Counter(), Counter()
    for Y, j, s, slack in rows(3, counts):
        assert Y[1].weight == 1 and 5 <= sum(v.weight > 0 for v in Y) <= 8
        assert sum(v.extra() > 0 for v in Y) == s <= 2
        assert 6-s <= j <= 7
        rest[s, j] += 1
    assert sum(rest.values()) == 68
    print('fifteen, triple mark, deletion tests', sorted(counts.items()))
    print('fifteen, triple mark, remaining surplus and small counts', sorted(rest.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

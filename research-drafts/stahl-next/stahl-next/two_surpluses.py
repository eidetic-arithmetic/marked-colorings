"""Small-class centers after two surplus points. See two-surpluses.md."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets, product
from math import comb as C
from typing import NamedTuple

from low_fifteen import remaining
from surplus_fifteen import Point, margin, total


# Three charges at 15,14,13 when the center survives, then sites and quadruples.
HM = (125, 69, 34, 1, 0)
STRICT = ((215, 123, 63, 2, 0), (235, 137, 72, 3, 0),
          (255, 151, 81, 4, 0), (255, 151, 81, 1, 1))
OTHER = ((180, 103, 53, 2, 0), (200, 117, 62, 0, 1))+STRICT


def add(*groups):
    return tuple(map(sum, zip(*groups))) if groups else (0,)*5


def difference(a, b):
    return tuple(x-y for x, y in zip(a, b))


@cache
def groups(v, slack):
    """All aggregate allowances at centers with combined data v."""
    return {g for L, R in product(multisets(OTHER, v.other), multisets(STRICT, v.strict))
            if (g := add(*((HM,)*v.hm+L+R)))[0] <= v.fee()+slack}


@cache
def portions(x, V, Q):
    """Possible part of the group Q at a particular remaining center x."""
    B = Point(*difference(V, x))
    slack = Q[0]-V.fee()
    return tuple(g for g in groups(x, slack) if difference(Q, g) in groups(B, slack))


def cases(Y, j, slack):
    """One budget on each of the three grounds for each aggregate comparison."""
    pos = [x for x in Y if x.extra()]
    rest = tuple(x for x in Y if not x.extra())
    assert len(pos) == 2 and sum(x.weight-x.count() for x in rest) == j-4
    U, V = total(pos), total(rest)
    price = []
    for x in pos:
        price.append(margin(Y, j, (x,))+V.fee(14)+U.fee(14)-x.fee(14)
                     -x.hm-11*(x.other+x.strict))
    # Postpone subtracting the common term Q[1].
    first = {}
    for A, B in product(*(groups(x, slack) for x in pos)):
        L = add(A, B)
        if L[0] > slack+U.fee():
            continue
        bill = min(price[0]-B[1]+A[3]+10*A[4], price[1]-A[1]+B[3]+10*B[4])
        first[L] = max(first.get(L, bill), bill)
    price13 = margin(Y, j, pos)+V.fee(13)-U.hm-10*(U.other+U.strict)
    for L, bound in first.items():
        for Q in groups(V, slack+U.fee()-L[0]):
            budgets = {15: 3003-275*j-L[0]-Q[0], 14: bound-Q[1],
                       13: price13-Q[2]+L[3]+9*L[4]}
            yield rest, U, V, L, Q, budgets


class Kind(NamedTuple):
    charge: int
    g: int
    trace: int = 0
    extra: int = 0
    triangle: bool = False

    def options(self):
        if self.trace:
            return ((self.trace, self.extra), (0, self.g))
        return ((0, self.g),)

    def cap(self, m, hits):
        if self.triangle:
            return self.extra+(C(m-2, 3) if hits == 1 else 0)
        if self.trace == 3:
            return min(self.g, self.extra+C(m-3, 2))
        return self.g


# Charge at first occurrence. Later charges can still use an earlier row.
TYPES = {
    13: (Kind(85, 3, 3, 2), Kind(90, 36, 3), Kind(90, 16, 3, 1),
         Kind(90, 120, 2, 0, True), Kind(97, 4, 3, 2), Kind(100, 5, 3, 2),
         Kind(106, 10, 3, 2), Kind(106, 37, 2), Kind(109, 121, 2, 1, True),
         Kind(112, 10, 2, 2), Kind(118, 410)),
    14: (Kind(163, 3, 3, 2), Kind(165, 45, 3), Kind(165, 165, 2, 0, True),
         Kind(171, 4, 3, 2), Kind(171, 11, 3, 1), Kind(185, 5, 3, 2),
         Kind(195, 11, 3, 2), Kind(199, 11, 2, 2), Kind(199, 18, 2),
         Kind(199, 166, 2, 1, True), Kind(199, 46, 3, 2), Kind(213, 552)),
    15: (Kind(275, 3, 3, 2), Kind(275, 55, 3), Kind(275, 220, 2, 0, True),
         Kind(282, 14, 3, 1), Kind(305, 20, 3, 2), Kind(330, 56, 3, 3),
         Kind(330, 20), Kind(330, 223, 2, 3, True), Kind(341, 726)),
}

# Pairs, triples -> maximum number of additional sites by quadruple count.
HIDE = {(0, 0): (41, 36, 30, 25, 18, 13), (1, 0): (26, 21, 15, 9, 7, 2),
        (0, 1): (33, 28, 21, 15, 11, 7), (1, 1): (17, 12, 7, 2),
        (0, 2): (23, 16, 11, 7, 3), (0, 3): (11,)}


@cache
def hide(a, q, n, chosen):
    for traces in product(*(v.options() for v in chosen)):
        p = sum(k == 2 for k, b in traces)
        t = sum(k == 3 for k, b in traces)
        e = sum(b for k, b in traces)
        row = HIDE.get((p, t), ())
        if q < len(row) and a+e <= row[q]:
            return True
        if not p and not t and n+(e+3)//4 <= 6:
            return True
        if not p and t == 1 and n+(max(0, e-2)+3)//4 <= 5:
            return True
    return False


@cache
def collision(U, V, L, Q, y, chosen):
    assert len(chosen) == 1+y.weight-y.count()
    return all(hide(L[3]+v[3], L[4]+v[4], U.count()+y.count(), chosen)
               for v in portions(y, V, Q))


def cycle(a, q, kind):
    for k, b in kind.options():
        if k == 0 and a+b+3*q <= 24+bool(q):
            return True
        if k == 3 and a+b+3*q <= 20:
            return True
        if k == 2 and 8*(a+b)+21*q < 126:
            return True
    return False


def cuts(j, H, V, L, Q):
    """Limits on reductions from full capacity outside subsets of H."""
    for r in range(1, min(4, len(H))+1):
        m = 13-r
        cap = {12: 293, 11: 210, 10: 126, 9: 126}[m]
        for I in combinations(range(len(H)), r):
            B = total([H[i] for i in I])
            z = j-4-(B.weight-B.count())
            e = L[3]+Q[3]+(m-4)*(L[4]+Q[4])
            if m == 12:
                # Alternatively keep all large classes centered on the twelve.
                gone = max(v[3]+8*v[4] for v in portions(B, V, Q))
                e = min(e, L[3]+8*L[4]+gone-V.fee(m)+B.fee(m))
            room = j*cap+e-C(m, 5)-z*C(m-1, 4)
            yield I, m, cap, room, z, e


def placements(j, H, outside, U, V, L, Q, table, budget):
    """Retain only necessary center choices in H, relaxing the others."""
    a, q = L[3]+Q[3], L[4]+Q[4]
    for v in table:
        cost = v.charge-table[0].charge
        if cost > budget:
            break
        if v == table[-1]:
            yield cost, v, ()
            break

        def possible(y):
            if y.count() == y.weight:
                return not collision(U, V, L, Q, y, (v,))
            return j > 5 or not cycle(a, q, v)

        eligible = [i for i, y in enumerate(H) if possible(y)]
        need = (3 if v.triangle else 1)-sum(map(possible, outside))
        for B in combinations(eligible, max(0, need)):
            yield cost, v, B


def feasible(m, j, rest, U, V, L, Q, budget, all_marks=False):
    """Can j classes respect the charges, capacities and collision tests?"""
    def keep(v):
        return v.weight > v.count() or v.weight == 2 or (all_marks and v.weight)
    H = tuple(v for v in rest if keep(v))
    outside = tuple(v for v in rest if not keep(v))
    checks = list(cuts(j, H, V, L, Q))
    room = [c[3] for c in checks]
    if any(b < 0 for b in room):
        return False
    eleven = [(k, j-2-z, 85-e) for k, (_, t, _, _, z, e) in enumerate(checks)
              if t == 11 and e < 85]
    free = budget+1
    choices = []
    for cost, v, B in placements(j, H, outside, U, V, L, Q, TYPES[m], budget):
        if not B:
            free = cost
            break
        penalty = []
        for I, t, cap, *_ in checks:
            hits = sum(i in I for i in B)
            penalty.append(max(0, cap-v.cap(t, hits)) if hits else 0)
        if all(b >= d for b, d in zip(room, penalty)):
            choices.append((cost, v, B, penalty))
    if free*j <= budget:
        return True
    assigned = [[] for _ in H]
    used = []

    def visit(left, money, start, bounds):
        if left*free <= money:
            return True
        for k in range(start, len(choices)):
            cost, v, B, penalty = choices[k]
            if cost*left > money:
                break
            if any(b < d for b, d in zip(bounds, penalty)):
                continue
            if any(collision(U, V, L, Q, H[i], A+(v,)) for i in B
                   for A in combinations(assigned[i], H[i].weight-H[i].count())):
                continue
            if any(sum(sorted([210-d[t] for d in used]+[210-penalty[t]])[:r]) < goal
                   for t, r, goal in eleven if len(used)+1 >= r):
                continue
            for i in B:
                assigned[i].append(v)
            used.append(penalty)
            if visit(left-1, money-cost, k, [b-d for b, d in zip(bounds, penalty)]):
                return True
            used.pop()
            for i in B:
                assigned[i].pop()
        return False

    return visit(j, budget, 0, room)


def reason(j, rest, U, V, L, Q, budgets):
    if min(budgets.values()) < 0:
        return 'charge'
    for m in (13, 15, 14):
        if not feasible(m, j, rest, U, V, L, Q, budgets[m]):
            return 'order '+str(m)
    for m in (13, 15, 14):
        if not feasible(m, j, rest, U, V, L, Q, budgets[m], True):
            return 'all marks '+str(m)


def survivors(h, counts):
    for Y, j, s, slack in remaining(h, Counter()):
        if s != 2 or j < 5 or Y[1].weight == 2:
            continue
        counts['rows'] += 1
        left = []
        for info in cases(Y, j, slack):
            rule = reason(j, *info)
            counts[rule or 'left'] += 1
            if not rule:
                left.append(info)
        if left:
            yield Y, j, left


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for h in (1, 2):
        counts = Counter()
        result = {}
        for Y, j, left in survivors(h, counts):
            assert all(x.hm == 0 and x.count() == 0 for x in Y if not x.weight)
            assert not total(Y).hm
            units = tuple(x.count() for x in Y if x.weight == 1)
            double = Y[0].count() if h == 2 else None
            key = (j, double, units)
            assert key not in result
            result[key] = len(left)
            print('small, at double, at units', key, 'remaining', len(left))
        if h == 1:
            assert counts['rows'] == 468
            assert result == {(5, None, (2, 2, 1, 1, 0)): 558,
                              (6, None, (2, 2, 1, 0, 0)): 174,
                              (7, None, (2, 2, 0, 0, 0)): 10,
                              (5, None, (2, 2, 1, 1, 1, 0)): 2}
        else:
            assert counts['rows'] == 232
            assert result == {(5, 1, (2, 2, 1, 1)): 3, (6, 0, (2, 2, 1, 1)): 1,
                              (5, 3, (2, 1, 1, 0)): 21, (6, 3, (2, 1, 0, 0)): 1}
        print('maximum mark', h, sorted(counts.items()), flush=True)


if __name__ == '__main__':
    verify()

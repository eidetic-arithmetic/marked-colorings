"""Every class larger than a triangle fits the marks at fourteen. See no-surplus.md."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb as C

from few_units import profiles, restriction, hm_bound, total
from link import types
from mixed_matchings import LIMITS
from paired_cycles import options


def budget(d, i, v, rest, losses):
    _, u, r, p = total(rest)
    single = 70 if d+i == 6 and v.weight else 34
    return 693+losses-single*u-53*r-63*p


def hard_limit(j, B):
    # At most j-4 charges below 90. Each charge of at least 118 costs 28 extra.
    return (B-86*(j-4)-90*4)//28


def preliminary(row):
    d, i, v, rest, j, slack = row
    losses = v.hm+10*(v.other+v.strict)
    B = budget(d, i, v, rest, losses)
    t = min(j, hard_limit(j, B))
    if t < 0:
        return False
    H = [y for y in rest if y.colors() < y.weight or y.weight+v.weight > 2]
    m = 13-len(H)
    if m < 10:
        return True
    losses += 10*sum(y.colors() for y in H)
    return C(m, 5) <= losses+t*C(m-1, 4)+(j-t)*37


def tables(caps):
    costs = types(14, caps(14))
    regular = sorted({(715-s, g, t) for (g, t, _), s in costs.items()})
    strict = [x for x in regular if x[2] < 4]

    @cache
    def choices(c):
        return tuple(((69, 1, 5),)*c.hm+a+b
                     for a in combinations_with_replacement(regular, c.other)
                     for b in combinations_with_replacement(strict, c.strict))
    return choices


def bill(A):
    return sum(l for l, g, t in A)


def lists(A):
    # A singleton is always counted individually.
    return tuple(sorted((g, t if g > 1 else 0) for l, g, t in A))


# Within a tuple we can choose the prescription. Different tuples are alternatives
# the class might have, each of which must work. Order as in paired_cycles.options.
def singles(n):
    return ((n, 0, 0, 0),)


def triple(n):
    return ((n, 0, 1, 0),)


def pair(n):
    return ((n, 0, 0, 1),)


def ordinary(limit):
    """A non-triangle case at charge at most limit in the 378-member theorem."""
    if limit < 90:
        return [singles(3)]
    if limit <= 96:
        return [singles(3), triple(1)]
    if limit <= 99:
        return [singles(4), triple(1)]
    if limit <= 105:
        return [singles(5), triple(1)]
    short = singles(10)+pair(2)
    if limit <= 111:
        short += triple(2)
    assert limit <= 117
    return [pair(0), short]


@cache
def hide(G, x, y=singles(0)):
    for (h, q, t, p), (i, a, b, c), (k, d, e, f) in product(options(G), x, y):
        if h+i+k <= LIMITS.get((p+c+f, t+b+e, q+a+d), -1):
            return True
    return False


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    choices = tables(caps)
    counts = Counter()
    checks = Counter()

    @cache
    def finish_cycle(V, remaining, slack, x):
        for Z in choices(remaining):
            if bill(Z) > remaining.cost()+slack:
                continue
            checks['forests'] += 1
            if not any(forest(h+i+k, q+a+d, t+b+e, p+c+f)
                       for (h, q, t, p), (i, a, b, c), (k, d, e, f)
                       in product(options(V), options(lists(Z)), x)):
                return False
        return True

    for row in profiles(lambda d, i: d <= 1 and i+2*d <= 8):
        d, i, v, rest, j, slack = row
        if not v:
            if j > 5 and not hm_bound(d, i, v, rest):
                assert 6 <= j <= 8
                counts['without surplus'] += 1
            continue
        if j == 4 or restriction(v, rest, j) or hm_bound(d, i, v, rest):
            continue
        counts['input'] += 1
        if not preliminary(row):
            continue
        counts[d, i, j] += 1
        H = [y for y in rest if y.colors() < y.weight]
        assert len(H) == j-4 and all(y.weight == 1 for y in H)
        for A in choices(v):
            available = slack+v.cost()-bill(A)
            if available < 0:
                continue
            V = lists(A)
            losses = sum(g for g, t in V)
            B = budget(d, i, v, rest, losses)
            tmax = min(j, hard_limit(j, B))
            if tmax < 0:
                continue
            # An assigned center at a full point of combined weight three.
            for u in sorted(set(rest)):
                if u.colors() < u.weight or u.weight+v.weight <= 2:
                    continue
                for Z in choices(u):
                    if bill(Z) > available+u.cost():
                        continue
                    for x in ordinary(117)+[pair(1)]:
                        assert hide(V+lists(Z), x)
                        checks['full'] += 1

            if j >= 7:
                assert j <= 8 and B <= (660 if j == 7 else 713)
                assert v.colors() == 2
                for x, y in product(ordinary(105), repeat=2):
                    assert hide(V, x, y)
                    checks['many'] += 1
                continue

            # Hard classes needed to pay the sites outside H.
            m = 13-len(H)
            assert (j, m) in ((5, 12), (6, 11))
            correction = 0
            if j == 5:
                assert total(rest).colors() >= 1
                correction = 14
            need = C(m, 5)+correction-losses
            tmin = next(t for t in range(j+1) if t*C(m-1, 4)+(j-t)*37 >= need)
            if tmin > tmax:
                continue
            assert tmin < 4
            # b is the (j-3)rd smallest charge, a bounds the (j-4)th.
            top = (B-tmin*118-86*(j-4))//(4-tmin)
            assert top <= 117
            for b in range(90, top+1):
                a = min(b, B-tmin*118-86*(j-5)-b*(4-tmin))
                assert a >= 86
                for x, y in product(ordinary(a), ordinary(b)):
                    if hide(V, x, y):
                        checks['pair'] += 1
                        continue
                    assert j == 5 and finish_cycle(V, total(rest), available, x)
                    checks['cycle'] += 1
    assert counts['input'] == 139
    assert checks == {'cycle': 194, 'forests': 34010, 'full': 2913,
                      'many': 928, 'pair': 27470}
    print('without surplus, remaining rows', counts.pop('without surplus'))
    print('surplus, input rows', counts.pop('input'))
    assert sum(counts.values()) == 15
    print('after preliminary test', sorted(counts.items()))
    print('list combinations checked', sorted(checks.items()))


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

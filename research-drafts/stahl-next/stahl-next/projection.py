"""Which small five-families can become large? See projection.md."""
from functools import cache
from math import comb as C

from heavy import graph, prefixes
from large_thirteen import shadow
from link import choose
from thirteen import masks


def threshold(m):
    return C(m-4, 4)-C(m-4, 2)


def projected(m):
    """Lower charges for a small original class on a smaller m-set."""
    triples = {
        12: [(13, 40), (14, 37), (16, 36)],
        13: [(14, 86), (15, 85), (16, 82)],
        14: [(15, 163), (16, 157)],
        15: [(16, 270)],
    }
    for n in range(m+1, 37):
        limits = {}
        if n >= 18 and m <= 21:
            t = 1 if n < 22 else 2
            limits[2] = 2*C(m-6, 4)-C(m-11+t, 4)-2
        if m <= 15:
            limits[3] = [v for start, v in triples[m] if n >= start][-1]
        if m == 12:
            limits[4] = limits[8] = 41
        yield n, limits


def small_charge(n, m):
    return min([threshold(m)]+list(dict(projected(m))[n].values()))


def short(m):
    """The full retained exception list survives. Enumerate greedy prefixes."""
    sets = masks(m-1, 5)
    top = m-4 if m <= 14 else 3
    allowed = dict(projected(m))
    nodes = 0

    @cache
    def forbidden(s, k):
        return sum(1 << i for i, a in enumerate(masks(m-1, k)) if not s & a)

    def visit(family, lost, pool):
        nonlocal nodes
        nodes += 1
        g = len(family)
        charge = lost.bit_count()-g
        if charge < threshold(m):
            lower = [0]*4
            for s in family:
                for k in range(4):
                    lower[k] |= forbidden(s, k)
            for n, limits in allowed.items():
                original = charge+sum(C(n-m, 4-k)*x.bit_count() for k, x in enumerate(lower))
                if original >= threshold(n):
                    assert g in limits and charge >= limits[g], (m, n, family, charge)
        if g == top:
            return
        cells = [sum(1 << i for i, s in enumerate(family) if s >> v & 1)
                 for v in range(m-1)]
        seen = set()
        for s in pool:
            key = tuple(sorted(cells[v] for v in range(m-1) if s >> v & 1))
            if key in seen:
                continue
            seen.add(key)
            new = lost | forbidden(s, 4)
            size = new.bit_count()
            limit = threshold(m)+top-1
            if size > limit:
                continue
            cap = min(limit, 2*size-lost.bit_count())
            tail = [x for x in pool if x != s and x & s
                    and (lost | forbidden(x, 4)).bit_count() <= size
                    and (new | forbidden(x, 4)).bit_count() <= cap]
            visit(family+[s], new, tail)

    visit([31], forbidden(31, 4), [s for s in sets[1:] if s & 31])
    return nodes


def tails(m):
    """Past 14, all long lists have a common triple and a two-point tail cover."""
    M = m-4
    for a in range(2, M-1):
        for b in range(2, a+1):
            for v in range(a, min(M-2, a+b)+1):
                for e in range(2):
                    def gap(d):
                        return (C(d-2, 2)+choose(d-2-a, 3-a)+choose(d-2-b, 3-b)
                                +(1-e)*choose(d-2-v, 4-v)+a+b+e-C(d, 2))
                    if gap(M) > 0:
                        assert a == b == 2 and e == 0 and v in (2, 3)
                        assert all(gap(d) > 0 for d in range(M, 33))


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for m in range(12, 37):
        assert all(shadow(g, m-6, 4)-g >= threshold(m)
                   for g in range(m-3, C(m-4, 2)))
        extra = threshold(m)+m-5-C(m-5, 4)-C(m-7, 3)
        assert extra < C(m-8, 2)
        assert extra < C(m-8, 3) or (m == 12 and extra == C(m-8, 3))
        assert 2*C(m-5, 4)-C(m-6, 4) >= threshold(m)+m-4
        if m >= 13:
            assert C(m-5, 4)+C(m-7, 3) <= threshold(m)
        if m >= 15:
            prefixes(m)
            graph(m-4)
            tails(m)
        if m >= 16:
            for t in range(1, 5):
                price = 2*C(m-6, 4)-C(m-11+t, 4)-2
                if price < threshold(m):
                    for n, limits in projected(m):
                        if 2*C(n-6, 4)-C(n-11+t, 4)-2 >= threshold(n):
                            assert 2 in limits and price >= limits[2]
    print('restriction above triangle size, prefixes', [(m, short(m)) for m in range(12, 16)])


if __name__ == '__main__':
    verify()

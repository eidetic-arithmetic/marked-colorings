"""Completing all weights at fourteen. See fourteen.md."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb as C

from few_units import hm_bound, profiles, total
from no_surplus import bill, lists, tables
from paired_cycles import options
from thirteen import masks, small
from unit_fourteen import blocks


def third_point():
    """Through a pair at charge <= 204, at most eight miss a common third."""
    triples = masks(11, 3)
    forbid = {s: sum(1 << i for i, a in enumerate(masks(11, 4)) if not s & a)
              for s in triples}
    nodes = Counter()

    def visit(g, family, lost, pool):
        nodes[g] += 1
        if len(family)+len(pool) < g:
            return
        assert len(family) < g, (g, family)
        if any(sum(s >> i & 1 == 0 for s in family+pool) <= 8 for i in range(11)):
            return
        cells = [sum(1 << i for i, s in enumerate(family) if s >> v & 1)
                 for v in range(11)]
        # In a counterexample every degree is at most g-9.
        ban = sum(1 << v for v, c in enumerate(cells) if c.bit_count() >= g-9)
        pool = [s for s in pool if not s & ban]
        if len(family)+len(pool) < g:
            return
        seen = set()
        for s in pool:
            key = tuple(sorted(cells[v] for v in range(11) if s >> v & 1))
            if key in seen:
                continue
            seen.add(key)
            new = lost | forbid[s]
            size = new.bit_count()
            if size > 204+g:
                continue
            cap = min(204+g, 2*size-lost.bit_count())
            tail = [x for x in pool if x != s and (lost | forbid[x]).bit_count() <= size
                    and (new | forbid[x]).bit_count() <= cap]
            visit(g, family+[s], new, tail)

    for g in range(12, 19):
        visit(g, [7], forbid[7], triples[1:])
    return sorted(nodes.items())


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('fourteen, triple missing one at charge 180, prefixes',
          [small(g, 180, 3, 1, 13) for g in (3, 4)])
    print('fourteen, third point missing eight, prefixes', third_point())
    choices = tables(caps)
    counts, checks = Counter(), Counter()
    # Extra charge, individual losses, triples, pairs.
    medium = [(0, 0, 0, 1), (0, 1, 1, 0), (16, 2, 1, 0)]
    for d, i, v, rest, j, slack in profiles(lambda d, i: d == 0 and i <= 8):
        if v or j <= 5 or hm_bound(d, i, v, rest):
            continue
        counts[j] += 1
        P = total(rest)
        assert P.colors() == i+5-j and P.strict == 0
        assert P.hm <= 2 or P.hm > 2*(i-6)
        assert i <= 7 or P.hm >= 5
        m = j-slack//34
        assert slack <= {6: 238, 7: 142, 8: 47}[j]
        if j == 7:
            assert m >= 3
            if m == 3:
                assert P.hm == 4 and P.other == 0
        elif j == 8:
            assert m >= 7 and P.colors() <= 3

        cases = list(combinations_with_replacement(medium, j-5))
        if j == 6:
            # A nonmedium among the two cheapest forces at least five.
            cases += [((170, 2, 0, 1),), ((170, 2, 1, 0),)]
        for Z in choices(P):
            room = slack+P.cost()-bill(Z)
            if room < 0:
                continue
            if (j == 6 and room >= 136) or (j == 7 and room >= 102) or j == 8:
                if P.other >= 2:
                    assert all(g <= 4 or t == 4 for l, g, t in Z)
            if j == 6 and room >= 170:
                assert P.other <= 1 or all(g <= 2 for l, g, t in Z)
                if room >= 204:
                    assert i == 6 and P.other <= 1 and all(g <= 2 for l, g, t in Z)
            G = tuple((g, t) for g, t in lists(Z) if g > 1)
            for case in cases:
                cost, h, t, p = map(sum, zip(*case))
                if cost > room or p == 3:
                    continue
                assert any(forest(h+a+r, b, t+c, p+u+e)
                           for (a, b, c, u), (r, e) in product(options(G), blocks(P.hm)))
                checks[j] += 1
    assert counts == {6: 14, 7: 10, 8: 3}
    assert 330+4*46+2*C(10, 3)+30 < C(12, 5)
    assert 210+max(210, 3*C(8, 3)+C(8, 2), 2*C(9, 3))+30 < C(11, 5)
    print('fourteen, last rows and cycle tests', [(j, counts[j], checks[j]) for j in sorted(counts)])


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

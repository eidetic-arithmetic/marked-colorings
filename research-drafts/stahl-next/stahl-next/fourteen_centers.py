"""Two surplus centers on fourteen points. See fourteen-centers.md."""
from collections import Counter
from math import comb as C

from heavy import graph, prefixes
from large_thirteen import shadow
from link import choose, combine, frontier, types


def large(caps):
    """All classes of size above 550, excluding Hilton--Milner."""
    assert caps(14) == [544, 578, 582, 592, 612, 646]
    assert all(shadow(g, 8, 4)-g >= 165 for g in range(11, 45))
    prefixes(14)
    graph(10)
    rows = types(14, caps(14))
    assert all(2 <= g <= 10 and (g <= 3 or t >= 3) for g, t, _ in rows)
    # A tail graph with at least five edges and a covering pair has a
    # vertex meeting all but at most one edge if the class is large.
    for a in range(2, 9):
        for b in range(2, a+1):
            for v in range(a, min(8, a+b)+1):
                for e in range(2):
                    g = a+b+e
                    if 5 <= g <= 10:
                        pay = (28+choose(8-a, 3-a)+choose(8-b, 3-b)
                               + (1-e)*choose(8-v, 4-v))
                        assert pay + g <= 45
    return rows


def remaining(rows):
    # h=4. q is the mass away from x. A tie requires q >= 7.
    R = frontier((g, size) for (g, t, _), size in rows.items())
    P = frontier((g, size) for (g, t, _), size in rows.items() if t < 4)
    assert R == ((10, 564), (9, 598), (2, 612))
    assert P == ((10, 564), (3, 578), (2, 592))
    for q in range(4, 13):
        b = 9+q
        total, through = 2002+(q+4)*715, 5*715+q*220
        allowed = P if q < 7 else R
        top = max(size for _, size in allowed)
        for u in range(2 if q == 4 else q+2):
            for r in range(b-u+1):
                for p in range(b-u-r+1):
                    j = b-u-r-p
                    need = total-550*j-646*u
                    if p*top + r*612 < need:
                        continue
                    E = u+max(g for g, size in combine(allowed, R, p, r)
                              if size >= need)
                    if through > j*550+p*top+(u+r)*220+E:
                        continue
                    if j <= 4 and E < (126, 126, 70, 42, 15)[j]:
                        continue
                    yield q, j, p, r, u, E


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for q, j, p, r, u, E in remaining(large(caps)):
        assert q == 4 or (q == 5 and u >= 2)
        assert r+u >= q+2
        counts[q, j] += 1
    assert counts == {(4, 4): 1, (5, 3): 3, (5, 4): 5, (5, 5): 2}
    print('two surplus centers at fourteen', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

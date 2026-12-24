"""Center and weight counts with a triple mark at fourteen. See six-centers.md."""
from collections import Counter
from itertools import product

from fourteen_centers import large
from link import combine, frontier


def candidates(rows):
    R = frontier((g, size) for (g, t, _), size in rows.items())
    P = frontier((g, size) for (g, t, _), size in rows.items() if t < 4)
    for a, d, i in product(range(1, 6), range(7), range(14)):
        # Points of weight three, two and one.
        w = 3*a+2*d+i
        z = a+d+i
        if w > 16 or not 5 <= z <= 14:
            continue
        q, b = w-3, w+5
        high = R if a >= 3 else P
        top = max(size for _, size in high)
        # HM centers are ordinary, or among weights reached by six points.
        limit = 1 if z == 5 else 1+i+2*d*(a+d >= 6)
        for u in range(limit+1):
            for j in range(b-u+1):
                if a == 1 and d == 0 and j < 4:
                    continue
                for p in range(b-u-j+1):
                    r = b-u-j-p
                    if p >= 5 and z < 14:
                        continue
                    if a == 1 and u+r > q+1:
                        continue
                    need = 2002+715*w-550*j-646*u
                    if p*top + r*612 < need:
                        continue
                    E = u+max(g for g, size in combine(high, R, p, r)
                              if size >= need)
                    if j <= 4 and E < (126,126,70,42,15)[j]:
                        continue
                    if 4*715+q*220 > 550*j+p*top+(u+r)*220+E:
                        continue
                    yield (a, d, i), (j, p, r, u, E)


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = list(candidates(large(caps)))
    counts = Counter(weights for weights, _ in rows)
    assert counts == {(1, 0, 4): 6, (1, 0, 5): 15, (1, 0, 6): 3}
    print('triple mark at fourteen', sorted(counts.items()))
    return rows


if __name__ == '__main__':
    from five import caps
    verify(caps)

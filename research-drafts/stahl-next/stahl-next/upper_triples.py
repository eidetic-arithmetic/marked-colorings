"""A bound on at least 23 points when no pair meets the class. See Upper-Triples.md."""

from functools import cache
from itertools import combinations
from math import comb as C

from pair_approximation import covers, hit
from repeated_core import triples


@cache
def covers3(m, k, p, maximum=16):
    """Number of k-covers of p triples, codegree <= 4, bounded maximum degree."""
    if k < 0 or k * maximum < p:
        return 0
    if not p:
        return C(m, k)
    return min(C(m, k), max(
        min(3*covers3(m-1, k-1, p-d, d), covers3(m-1, k-1, p-d, d) + covers(m-1, k, d, 4))
        for d in range((p-1)//k+1, min(p, maximum)+1)))


def singleton(m, p):
    return min(hit(m, 4, 0), 4**4+(m-7)*p)


def four_cover(n):
    m = n-4
    assert covers(m-1, 4, 14, 4) <= 2
    total = max(singleton(m, p)+3*min(singleton(m, p), covers3(m, 4, p, 13))
                for p in range(65))
    degree = C(m-1, 2)-C(m-5, 2)
    double = max(hit(m, 3, 16)+1,
                 2*max(t*degree+(3-t)**2*(m-2) for t in range(3)))
    return total+3*double+4*m+1


def witnesses(left=(5,)*4, mask=0, cells=()):
    """Membership region sizes for four distinct meeting sets with empty core."""
    regions = (7, 11, 13, 14, 3, 5, 6, 9, 10, 12)
    if mask == len(regions):
        members = cells+tuple((1 << i, n) for i, n in enumerate(left))
        if all(1 <= sum(n for j, n in cells if j & pair == pair) < 5
               for pair in regions[4:]):
            yield members
        return
    region = regions[mask]
    for n in range(1+min(left[i] for i in range(4) if region >> i & 1)):
        rest = tuple(v-n*(region >> i & 1) for i, v in enumerate(left))
        yield from witnesses(rest, mask+1, cells+((region, n),))


@cache
def sample(n):
    """Map pair count to highest four-cover count, including larger minimal samples."""
    out = {}
    for members in witnesses():
        def transversals(k):
            return sum((-1)**mask.bit_count()
                       * C(n-1-sum(v for j, v in members if j & mask), k)
                       for mask in range(16))
        p = transversals(2)
        out[p] = max(out.get(p, 0), transversals(4))
        if p == 20:
            # A common four-set on three of the four witnesses.
            assert any(mask.bit_count() == 3 and v == 4 for mask, v in members)
        elif p >= 18:
            assert p == 18
            # Full graph of pair transversals. Check every way to cover it.
            points = [mask for mask, v in members for _ in range(v)]
            edges = [(1 << i) | (1 << j) for i, a in enumerate(points)
                     for j, b in enumerate(points[:i]) if a | b == 15]
            assert len(edges) == p
            for k in (4, 5):
                masks = (sum(1 << j for j in c) for c in combinations(range(len(points)), k))
                assert sum(all(v & e for e in edges) for v in masks) == (0 if k == 4 else 4)
    # Minimal sample of five, respectively six.
    five = sum(C(5, i)*C(n-6, 4-i) for i in range(2, 5))+5*C(n-7, 2)
    out[15] = max(out[15], five+n-9, sum(C(6, i)*C(n-7, 4-i) for i in range(2, 5)))
    out[16] = max(out[16], five+C(n-8, 2))
    return out


def holes(n, missing):
    """Bonferroni applied to disjointness witnesses of missing pair transversals."""
    return max(C(n-8, 2)*i - C(i, 2) - (n-10)*min(4*i, C(i, 2)) for i in range(missing+1))


def common(n):
    caps = sample(n)
    m = n-3
    bound = [0]*18
    one = [0, hit(m-1, 3, 16), C(m-2, 2)-C(m-6, 2), m-3, 1]
    two = [C(m, 3)-C(m-c, 3)+(4-c)**2*(m-5) for c in range(5)]
    for size in range(1, 18):
        keep = max(v-holes(n, p-size) for p, v in caps.items() if p >= size)
        for d in range(1, 6):
            for e in range(1, d+1):
                p = size-d-e+1
                if not 0 <= p <= (d-1)*(e-1)+(5-d)*d:
                    continue
                D = min(d, 4)
                limit = covers(m, 4, p, D)
                if not limit:
                    continue
                # If e=1 then A_i belongs to the singleton comparison.
                for a in (range(65) if e == 1 else [0]):
                    ax = hit(m, 4, p)
                    bx = min(two[0], covers(m, 3, p, D))
                    ai = min(limit, one[e-1] if e > 1 else singleton(m, a))
                    aj = min(limit, one[d-1] if d > 1 else singleton(m, a))
                    bi, bj = two[e-1], two[d-1]
                    if e == 1:
                        ax = min(ax, covers3(m, 4, a))
                        aj = min(aj, covers3(m, 4, a))
                        bi = min(bi, covers3(m, 3, a))
                        if d == 1 and not p:
                            ax = min(ax, singleton(m, a))
                    center = min(keep, C(m, 2)+ax+bi+bj)
                    off = min(ai+aj+bx, covers(n-1, 5, size, 5))
                    total = center+off
                    if (d, e, p) == (4, 1, 4):
                        # Either few exceptions, or all but two force a large shadow.
                        count = sum(C(m-1-i, m-3-i) for i in range(3))
                        through = 2*(C(m+1, 3)-C(m-4, 3))-C(m, 2)
                        total = min(total, max(count+1+center, off+through+m-3))
                    bound[size] = max(bound[size], total)
    return bound[1:]


@cache
def bounds(n):
    assert n >= 23
    high = four_cover(n)
    top = min(5**5, 3375*C(n, 2)//(C(n, 2)+100))
    patterns = [('123', '124', '134', '234'), ('123', '145', '235'), ('123', '145', '246')]
    noncentral = [triples(n, row, C(n, 5)) for row in patterns]
    central = common(n)
    return top, high, max(noncentral), max(central)


CEILINGS = {
    # n: (unrestricted shape outside both lists, exceptional list, four-set and outlier)
    23: (2660, 2440, 2611),
    24: (2841, 2744, 2942),
    25: (3039, 3066, 3293),
    26: (3320, 3406, 3664),
    27: (3664, 3764, 4055),
    28: (4025, 4140, 4466),
    29: (4403, 4534, 4897),
    30: (4798, 4946, 5348),
    31: (5210, 5376, 5819),
    32: (5639, 5824, 6310),
}


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for n, row in CEILINGS.items():
        b = bounds(n)
        print(n, 'no pair', b, 'list bounds', row[1:], flush=True)
        assert row == (max(b), sample(n)[18]+4, sample(n)[20]+6)


if __name__ == '__main__':
    verify()

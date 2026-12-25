"""Direct checks of the overlap and price inequalities on triples."""
from collections import defaultdict
from itertools import combinations, combinations_with_replacement
from math import comb as C
from random import Random

from check_colored_edges import partition
from pair_overlap import credit, discount, shortage


def value(edges):
    """2e minus the overcount from summing individual edges on triples."""
    blocks = defaultdict(set)
    for p, color in edges.items():
        blocks[color].add(p)
    total = 0
    for block in blocks.values():
        points = {v for p in block for v in p}
        total += 2*len(block)-sum(max(0, len(block.intersection(combinations(t, 2)))-1)
                                 for t in combinations(sorted(points), 3))
    return total


def verify(m, hits, edges, groups, corr):
    degree = [0]*m
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    cap = sum(max(0, d-6) for d in degree)
    scale = min(m-3, 10)
    actual = scale*sum(C(group.bit_count(), 2) for group in groups)-corr
    r = min(m, sum(hits))
    deficit, waste = [0]*4, [0]*4
    for i, j, k in combinations(range(m), 3):
        site = (1 << i) | (1 << j) | (1 << k)
        f = sum(bool(site & mask) for mask in groups)
        f += len({edges[p] for p in ((i, j), (i, k), (j, k)) if p in edges})
        for q in range(4):
            deficit[q] += max(0, 3-q-f)
            waste[q] += max(0, q+f-3)
    for q in range(4):
        need, excess, allowance = credit(m, q, r, len(edges), cap, scale)
        assert shortage(m, q, r, len(edges), cap) <= need <= deficit[q]
        assert excess <= 4*waste[q]
        # Extremal choices of discount price, zero and the full deficit price.
        assert need-allowance <= deficit[q]-actual+15*(sum(hits)-r)


def samples():
    rng = Random(305)
    small = large = 0
    pairs = list(combinations(range(5), 2))
    for mask in range(1 << len(pairs)):
        edges = partition((p for j, p in enumerate(pairs) if mask >> j & 1), rng)
        corr = value(edges)
        for hits in combinations_with_replacement(range(5), 5):
            groups = [1 << i for i, x in enumerate(hits) for _ in range(x)]
            verify(5, hits, edges, groups, corr)
            small += 1
    for m in (8, 12, 13, 16, 20, 21, 22, 23, 24):
        pairs = list(combinations(range(m), 2))
        for r in (0, 1, 4, 7, 12, 14, m-2, m-1, m, m+5, 2*m):
            for _ in range(16):
                edges = partition(rng.sample(pairs, rng.randint(0, min(4*m, len(pairs)))), rng)
                groups = []
                hits = [0]*m
                while sum(hits) < r:
                    choices = [i for i, h in enumerate(hits) if h < 4]
                    size = min(r-sum(hits), rng.randint(1, 4), len(choices))
                    g = rng.sample(choices, size)
                    groups.append(sum(1 << i for i in g))
                    for i in g:
                        hits[i] += 1
                verify(m, hits, edges, groups, value(edges))
                large += 1
    return small, large


def totals():
    count = 0
    for z in range(5, 12):
        marks = set(range(z))
        for kind in ('ordinary', 'marked', 'triangle'):
            for t in ([3] if kind == 'triangle' else range(6)):
                for k in range(t+1):
                    if kind == 'marked' and (k == z or (t == 5 and k != 5)):
                        continue
                    points = list(range(k))+list(range(z, z+t-k))
                    if kind == 'triangle':
                        edges = list(combinations(points, 2))
                    else:
                        center = z-1 if kind == 'marked' else z+5
                        edges = [(i, center) for i in points]
                    bill = 0
                    for pair in combinations(marks, 2):
                        if any(set(p) == set(pair) for p in edges):
                            continue
                        group = {v for p in edges if set(p).intersection(pair)
                                 for v in p if v not in marks}
                        if group:
                            bill += 10*C(len(group), 2)
                        else:
                            bill -= value({p: 0 for p in edges if marks.isdisjoint(p)})
                    assert bill == discount(z, kind, t, k)
                    count += 1
    return count


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Small, grouped, class totals', *samples(), totals())

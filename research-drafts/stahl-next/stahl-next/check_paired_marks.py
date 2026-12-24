"""Direct triple enumeration for the paired-mark inequalities."""
from itertools import combinations, combinations_with_replacement
from random import Random

from paired_marks import shortage, waste4


def verify(m, hits, edges, groups=None, stars=None):
    degree = [0]*m
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    cap = sum(max(0, d-6) for d in degree)
    r = min(m, sum(hits))
    need = [shortage(m, q, r, len(edges), cap) for q in range(4)]
    deficit = [0]*4
    waste = [0]*4
    for i, j, k in combinations(range(m), 3):
        f = hits[i]+hits[j]+hits[k]+((i, j) in edges)+((i, k) in edges)+((j, k) in edges)
        if groups is not None:
            site = (1 << i) | (1 << j) | (1 << k)
            g = sum(bool(site & group) for group in groups)
            g += sum(bool(site & center and site & leaves) for center, leaves in stars)
            assert g <= f
        else:
            g = f
        for q in range(4):
            deficit[q] += max(0, 3-q-f)
            waste[q] += max(0, q+g-3)
    for q in range(4):
        assert need[q] <= deficit[q]
        assert waste4(m, q, r, len(edges), need[q]) <= 4*waste[q]


def samples():
    small = large = 0
    m = 5
    pairs = list(combinations(range(m), 2))
    for mask in range(1 << len(pairs)):
        edges = {pair for i, pair in enumerate(pairs) if mask >> i & 1}
        for hits in combinations_with_replacement(range(5), m):
            verify(m, hits, edges)
            small += 1

    rng = Random(31)
    for m in (8, 12, 16, 20, 22, 23, 24, 25, 26):
        for r in (0, 1, 4, 7, 11, m-2, m, m+3):
            for _ in range(12):
                edges, stars, groups = set(), [], []
                for i in range(rng.randrange(2*m)):
                    center = rng.randrange(m)
                    available = [j for j in range(m)
                                 if j != center and tuple(sorted((center, j))) not in edges]
                    leaves = rng.sample(available, min(len(available), rng.randint(1, 5)))
                    stars.append((1 << center, sum(1 << j for j in leaves)))
                    edges.update(tuple(sorted((center, j))) for j in leaves)
                hits = [0]*m
                while sum(hits) < r:
                    available = [i for i in range(m) if hits[i] < 4]
                    size = min(len(available), r-sum(hits), rng.randint(1, 4))
                    group = rng.sample(available, size)
                    groups.append(sum(1 << j for j in group))
                    for j in group:
                        hits[j] += 1
                verify(m, hits, edges, groups, stars)
                large += 1
    return small, large


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Labelled graphs with sorted hits, grouped samples', *samples())

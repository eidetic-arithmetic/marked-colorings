"""Compare the four-set color prices with direct counts, including triangles."""
from itertools import combinations, product
from math import comb as C
from random import Random

from colored_edges import isolated, reserve, sites, unhit8
from thirtythree import reserve as old


def partition(edges, rng):
    """Partition a simple graph into stars with at most five edges and triangles."""
    left = set(edges)
    colors = {}
    while left:
        i, j = rng.choice(sorted(left))
        common = [v for v in range(j+1)
                  if pair(i, v) in left and pair(j, v) in left]
        if common and rng.randrange(2):
            k = rng.choice(common)
            block = [(i, j), pair(i, k), pair(j, k)]
        else:
            center = rng.choice((i, j))
            choices = [p for p in sorted(left) if center in p]
            block = rng.sample(choices, rng.randint(1, min(5, len(choices))))
        label = len(colors)
        colors.update(dict.fromkeys(block, label))
        left.difference_update(block)
    return colors


def pair(i, j):
    return min(i, j), max(i, j)


def verify(m, colors, hits, rates):
    # Count one forced payment per color, regardless of its number of edges.
    degree = [0]*m
    inside = set()
    edges = 0
    for (i, j), label in colors.items():
        degree[i] += 1
        degree[j] += 1
        if not hits[i] and not hits[j]:
            inside.add(label)
        if hits[i]+hits[j] <= 1:
            edges += 1
    high = sum(max(0, d-4) for d in degree)
    need = 0
    for four in combinations(range(m), 4):
        r = sum(hits[i] for i in four)
        if r < 2:
            forced = {colors[p] for p in combinations(four, 2) if p in colors}
            need += max(0, 2-r-len(forced))
    s, c = hits.count(0), hits.count(1)
    for h, b, a in rates:
        bound = isolated(s, c, h, b, a)
        assert reserve(m, sum(hits), h, b, a) <= bound
        assert bound <= need+h*high+b*len(inside)+a*edges
        if s == m:
            assert unhit8(m, h, b) <= 8*(need+h*edges+b*len(inside))


def check():
    rng = Random(30)
    for m in range(4, 25):
        blocks = [[(0, i) for i in range(1, j+1)] for j in range(1, min(6, m))]
        blocks.append([(0, 1), (0, 2), (1, 2)])
        for j in range(1, min(6, m)):
            actual = max(sum(any(i in x and k in x for i, k in block)
                             for x in combinations(range(m), 4))
                         for block in blocks if len(block) == j)
            assert actual == sites(m, j)
    small = 0
    pairs = list(combinations(range(5), 2))
    for mask in range(1 << len(pairs)):
        colors = partition((p for i, p in enumerate(pairs) if mask >> i & 1), rng)
        for hits in product(range(3), repeat=5):
            verify(5, colors, hits, ((0, 1, 0), (1, 2, 0), (1, 0, 2)))
            small += 1
    large = 0
    for m in range(6, 25):
        pairs = list(combinations(range(m), 2))
        for _ in range(12):
            edges = rng.sample(pairs, rng.randint(m//2, min(len(pairs), 4*m)))
            colors = partition(edges, rng)
            for r in (0, m//3, m//2, m-1, m, m+2):
                q = rng.randint(max(0, r-m), r//2)
                hits = [0]*(m-r+q)+[1]*(r-2*q)+[2]*q
                rng.shuffle(hits)
                verify(m, colors, hits, ((0, 0, 0), (2, 5, 3), (25, 10, 0),
                                         (40, 55, 0), (55, 20, 15), (70, 40, 5)))
                large += 1
    for m in range(10, 25):
        for r in range(m+1):
            for h in (0, 10, 25, 40, 55, 70):
                assert reserve(m, r, h, 0) >= old(m, r, h, True)
    print('Five-point tests', small, 'larger samples', large)
    print('Example', old(24, 9, 40, True), reserve(24, 9, 40, 60)-11*60)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    check()

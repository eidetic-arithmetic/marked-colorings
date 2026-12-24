"""Direct tests for the extra payments in thirtythree.md."""
from itertools import combinations
from pathlib import Path
from random import Random

from thirtythree import isolated, reserve


def verify(m, edges, hits, rates):
    degree = [0]*m
    for i, j in edges:
        degree[i] += 1
        degree[j] += 1
    s, c = hits.count(0), hits.count(1)
    high = sum(max(0, k-4) for k in degree)
    need = extra = 0
    for a, b, i, j in combinations(range(m), 4):
        r = hits[a]+hits[b]+hits[i]+hits[j]
        if r < 2:
            e = sum(pair in edges for pair in combinations((a, b, i, j), 2))
            if not e:
                need += 2-r
            if not r and e == 1:
                extra += 1
    for rate in rates:
        assert isolated(s, c, rate) <= need+rate*high
        assert reserve(m, sum(hits), rate) <= need+rate*high
        assert isolated(s, c, rate, True) <= need+extra+rate*high
        assert reserve(m, sum(hits), rate, True) <= need+extra+rate*high


def samples():
    random = Random(33)
    total = 0
    for line in Path(__file__).with_name('thirtythree.txt').read_text().splitlines():
        z, d, case, lo, hi, *row = map(int, line.split())
        rates = set(row[29:29+2*row[28]:2]) | {25, 55, 80}
        m = 33-z
        pairs = list(combinations(range(m), 2))
        for size in (lo, (lo+hi)//2, hi):
            edges = set(random.sample(pairs, size))
            for r in (0, 8, 11, m-1, m, m+2):
                q = random.randint(max(0, r-m), r//2)
                hits = [0]*(m-r+q)+[1]*(r-2*q)+[2]*q
                random.shuffle(hits)
                verify(m, edges, hits, rates)
                total += 1
    return total


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Graph and mark samples', samples())

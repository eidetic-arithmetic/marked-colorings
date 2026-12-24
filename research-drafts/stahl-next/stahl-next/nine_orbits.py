"""One representative per intersecting family of at least six triples on seven."""
from dominant import graph, enumerate_max
from itertools import combinations, permutations

V = list(combinations(range(7), 3))
perm = [[V.index(tuple(sorted(p[i] for i in t))) for t in V]
        for p in permutations(range(7))]

def orbit(x):
    ids = [i for i in range(35) if x >> i & 1]
    for p in perm:
        yield sum(1 << p[i] for i in ids)

maximal = set(enumerate_max(graph(7, 3)))
assert len(maximal) == 6127
families = set()
while maximal:
    x = maximal.pop()
    maximal.difference_update(orbit(x))
    y = x
    while y:
        if y.bit_count() >= 6:
            families.add(y)
        y = (y-1) & x

reps = []
while families:
    x = families.pop()
    families.difference_update(orbit(x))
    reps.append(x)
assert len(reps) == 530
for x in sorted(reps):
    print(x)

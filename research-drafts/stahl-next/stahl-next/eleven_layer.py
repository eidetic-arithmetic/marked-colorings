"""Exact six-point and spectral inequalities at m = 11. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, permutations
from math import comb


# Index triples by lexicographic order. The first 4 bits below instead
# use the order of triples on the first 4 points, omitting all others.
triples = list(combinations(range(6), 3))
idx = {t: i for i, t in enumerate(triples)}
opposite = [idx[tuple(x for x in range(6) if x not in t)] for t in triples]
pairs = [[] for _ in range(4)]
for i, j in combinations(range(20), 2):
    pairs[3 - len(set(triples[i]) & set(triples[j]))].append((i, j))
neighbors = [set() for _ in triples]
for i, j in pairs[1]:
    neighbors[i].add(j)
    neighbors[j].add(i)
if list(map(len, pairs)) != [0, 90, 90, 10]:
    raise ArithmeticError("distance classes")

# All coordinate orderings and optional complementation of triples.
perms = []
for p in permutations(range(6)):
    perm = tuple(idx[tuple(sorted(p[i] for i in t))] for t in triples)
    perms.extend([perm, tuple(opposite[i] for i in perm)])


def mask(bits):
    return sum(b << i for i, b in enumerate(bits))


def patterns():
    """Yield a table for the whole orbit, keeping repetitions for averaging."""
    seen = bytearray(1 << 20)
    for i in range(1 << 20):
        if seen[i]:
            continue
        bits = [(i >> j) & 1 for j in range(20)]
        orbit = []
        for perm in perms:
            row = [bits[j] for j in perm]
            code = mask(row)
            seen[code] = seen[(1 << 20) - 1 - code] = 1
            orbit.append(row)
        yield bits, orbit
    if sum(seen) != 1 << 20:
        raise ArithmeticError("missing orbit")


core = list(combinations(range(4), 3))
links = [[(i, j, p) for i, j in combinations(range(4), 2)] for p in (4, 5)]
indices = [[idx[t] for t in group] for group in (core, *links)]
tests = {0: {0: -485, 63: 212}, 1: {11: -711, 52: 482},
         3: {1: -862, 30: 96, 31: 862, 33: -96}}


def square(row):
    # The fourth anchor triple must receive bit 0.
    flip = row[indices[0][-1]]
    y, a, b = [mask(row[j] ^ flip for j in group) for group in indices]
    test = tests.get(y, {})
    u, v = test.get(a, 0), test.get(b, 0)
    return u*u + 9*u*v


def local(bits, orbit):
    def cut(i, j):
        return bits[i] ^ bits[j]

    def best(i, j):
        return min(cut(i, a) + cut(a, b) + cut(b, j)
                   for a in neighbors[i] for b in neighbors[j]
                   if b in neighbors[a])

    g = [best(i, j) for i, j in pairs[3]]
    d = sum(min(u, v) for u, v in combinations(g, 2))
    p, q, r = [F(sum(cut(i, j) for i, j in group), len(group))
               for group in pairs[1:]]
    phi = F(sum(map(square, orbit)), 10**10)
    return F(d, 90) + p/3 + (69*q - 224*r)/500 + phi


def spectral(j):
    def b(t):
        total = sum((-1)**i * comb(j, i) * comb(11-j+i, t)
                    * comb(11-i, t-i) for i in range(min(t, j)+1))
        return (1 - F(total, comb(11, t)**2))/2

    p, q, r = map(b, (1, 2, 3))
    return r - q/2 - 47*p/300, (5*p - 69*q + 224*r)/500


if __name__ == "__main__":
    values = [local(bits, orbit) for bits, orbit in patterns()]
    lo, hi = zip(*(spectral(j) for j in range(1, 12, 2)))
    print("orbits", len(values), "local maximum", max(values))
    print("spectral minimum", min(lo), "spectral maximum", max(hi))
    if not (len(values) == 690 and max(values) <= F(339, 1000)
            and min(lo) == F(553, 3300) and max(hi) == F(1223, 7500)
            and F(339, 1000) + max(hi) < 3*min(lo)):
        raise ArithmeticError("bound")

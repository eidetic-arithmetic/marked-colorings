"""An exact twelve-letter counterexample to arbitrary name deletion.

Python 3, standard library. Residual lists in lexicographic order on sites.
"""
from itertools import combinations

U = frozenset(range(12))
H = {9, 10, 11}
h = [1]*9 + [3, 2, 2]
A, B = {0, 1, 2}, {3, 4, 5}
Z = {6, 7, 8}
data = """
8 7 5 7 8 9 045 35 25 7 5 7 8 9 045 35 25 5
7 7 7 057 35 57 5 5 5 056 35 56 7 7 057 35 57 9
045 35 25 059 35 25 0345 0125 123 8 8 7 8 9 048 38 28 7
7 7 9 047 37 27 7 8 9 046 36 26 7 9 047 37 27 9
048 38 28 049 39 29 0134 0124 123 7 7 8 9 047 37 27 7 8
9 046 36 26 8 9 047 37 27 9 048 38 28 049 39 29 0134 0124
123 7 7 7 067 36 67 7 7 037 23 07 9 047 37 27 079 37
27 0347 0127 123 7 7 067 36 67 9 046 36 26 069 36 26 0346 0126
136 9 047 37 27 079 37 27 0347 0127 123 049 39 29 0134 0124 123 0349
0129 123 01234 8 8 8 8 9 458 58 58 5 7 8 9 045 35 25
5 8 9 456 56 56 8 9 045 35 25 9 458 58 58 459 59 59
1345 0145 125 5 7 8 9 045 35 25 5 8 9 456 56 56 8 9
045 35 25 9 458 58 58 459 59 59 1345 0145 125 5 5 5 056 35
56 7 7 057 35 57 9 045 35 25 059 35 25 0345 0125 123 5 5
056 35 56 9 456 56 56 569 56 56 3456 0156 156 9 045 35 25 059
35 25 0345 0125 123 459 59 59 1345 0145 125 3459 0159 125 01235 8 7 8
9 048 38 28 8 8 9 468 68 68 8 9 048 38 28 9 489 48
18 489 89 89 1348 0148 128 7 8 9 046 36 26 7 7 047 37 27
9 048 38 28 049 39 29 0134 0124 123 8 9 046 36 26 8 468 68
68 469 69 69 1346 0146 126 9 048 38 28 049 39 29 0134 0124 123 489
89 89 1348 0148 128 1349 0149 129 01234 7 8 9 046 36 26 8 9 047
37 27 9 048 38 28 049 39 29 0134 0124 123 8 9 046 36 26 9
468 68 68 469 69 69 1346 0146 126 8 048 38 28 049 39 29 0134 0124
123 489 89 89 1348 0148 128 1349 0149 129 12346 7 7 067 36 67 9 046
36 26 069 36 26 0346 0126 136 7 047 37 27 079 37 27 0347 0127 123
049 39 29 0134 0124 123 0349 0129 123 01236 9 046 36 26 069 36 26 0346
0126 136 469 69 69 1346 0146 126 3469 0169 126 01235 049 39 29 0134 0124 123
0349 0129 123 01236 1349 0149 129 12346 01269
""".split()


def subsets(S, n):
    return [frozenset(e) for e in combinations(sorted(S), n)]


sites = subsets(U, 4)
assert len(data) == len(sites)
R = {e: set(map(int, row)) for e, row in zip(sites, data)}
charges = [{(i, j) for j in range(3-h[i])} for i in U]
F = {e: R[e].union(*(charges[i] for i in e)) for e in sites}
for e in sites:
    assert len(F[e]) == 9
    assert R[e] <= set(range(10))
    for f in subsets(U-e, 4):
        assert not F[e] & F[f]
assert len(set.union(*F.values())) == 30
for c in range(10):
    assert not frozenset.intersection(*(e for e in sites if c in R[e]))
assert all(6 not in R[e] for e in sites if not e & H)
for i in Z:
    assert R[frozenset(A|{i})] == R[frozenset(B|{i})] == {i+1}


def union(D, S):
    return set.union(*(D[e] for e in subsets(S, 4)))


assert union(R, A|H) == set(range(6))
assert union(R, B|H) == set(range(7))


eligible = set(range(10)) - union(R, U-H)
frequency = {c: sum(c in R[frozenset(H | {i})] for i in U-H)
             for c in eligible}
assert frequency == {0: 7, 1: 9, 2: 9, 3: 8, 4: 4, 6: 5}
for c in eligible:
    if frequency[c] == max(frequency.values()):
        assert union(R, A|H)-{c} != union(R, B|H)-{c}


def readings(a, b, z):
    def columns(t):
        return set.union(*(F[frozenset(t|{j})] for j in z))
    return (len(union(F, U-a-z)), len(union(F, U-b-z)),
            len(columns(a) & columns(b)))


assert readings(A, B, Z) == (15, 14, 9)
assert readings(A, {3, 4, 9}, Z) == (15, 15, 9)
assert readings(A, {3, 5, 9}, Z) == (15, 15, 8)
print("495 sites verified, shared and opposite counts checked")

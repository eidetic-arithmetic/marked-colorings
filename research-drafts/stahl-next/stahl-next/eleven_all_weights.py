"""Optional finite checks for the two choices in Eleven-All-Weights.md."""
from collections import Counter
from itertools import combinations, product

Q = frozenset(range(10))
C = frozenset(range(6, 10))
BLOCKS = (frozenset(range(3)), frozenset(range(3, 6)), C)


def subsets(s, n):
    return list(map(frozenset, combinations(s, n)))


def suitable(t, l, j):
    return (all(not b <= l - j for b in BLOCKS)
            and all(not C <= t | p for p in subsets(j, 2)))


def low_labels():
    sizes = Counter()
    for t in subsets(Q, 3):
        l = Q - t
        triples = subsets(l, 3)
        good = {j for j in triples if suitable(t, l, j)}
        seen = {next(iter(good))}
        while True:
            new = {j for j in good - seen if any(len(j & k) == 2 for k in seen)}
            if not new:
                break
            seen.update(new)
        assert seen == good
        assert all(any(len(j & k) >= 2 for k in good) for j in triples)
        assert any(not C <= l - p for k in good for p in subsets(k, 2))
        sizes[len(good)] += 1
    print("suitable triples by count", sorted(sizes.items()))


def records():
    # Zero stands for an unrecorded position. Positive labels are
    # ordered by decreasing multiplicity, breaking ties by their index.
    tested = 0
    for seq in product(range(5), repeat=4):
        hist = Counter(seq)
        ranks = sorted(set(seq) - {0}, key=lambda g: (-hist[g], g))
        for x, y in combinations(range(4), 2):
            if not seq[x] or not seq[y]:
                continue
            if ranks.index(seq[x]) < ranks.index(seq[y]):
                x, y = y, x
            g = seq[y]
            if ranks.index(g) == 0:
                continue
            tested += 1
            assert not any(seq[z] == g for z in range(4) if z not in (x, y))
    print("pairs after the first-list exclusion", tested)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    low_labels()
    records()

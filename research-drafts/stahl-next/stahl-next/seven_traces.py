"""Maximal lists of missing names and all their words for seven-traces.md."""
from itertools import combinations, combinations_with_replacement, permutations, product

OPTIONS = [tuple(c for c in range(4) if mask >> c & 1) for mask in range(16)]
IMAGES = [tuple(sum(1 << p[c] for c in names) for names in OPTIONS)
          for p in permutations(range(4))]


def feasible(row):
    # Each omitted pair allows a D-color, and each color needs a
    # different omitted pair witnessing its occurrence on D.
    if any(a | b == 15 for a, b in combinations(row, 2)):
        return False
    witnesses = []
    for c in range(4):
        free = [v for v, mask in enumerate(row) if not mask >> c & 1]
        witnesses.append(set(combinations(free, 2)))
    return all(len(set.union(*part)) >= r
               for r in range(1, 5) for part in combinations(witnesses, r))


def maximal(row):
    for i, mask in enumerate(row):
        for c in OPTIONS[15 ^ mask]:
            if feasible(row[:i] + (mask | (1 << c),) + row[i+1:]):
                return False
    return True


def rows():
    for row in combinations_with_replacement(range(1, 15), 7):
        if any(tuple(sorted(p[a] for a in row)) < row for p in IMAGES):
            continue
        if feasible(row) and maximal(row):
            yield row


if __name__ == '__main__':
    profiles = list(rows())
    assert len(profiles) == 21
    for profile in profiles:
        words = [w for w in product(*(OPTIONS[a] for a in profile))
                 if len(set(w)) <= 3]
        assert 0 < len(words) <= 192
        print(len(words))
        for word in words:
            print(''.join(map(str, word)))

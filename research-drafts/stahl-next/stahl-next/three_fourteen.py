"""Replay the five word obstructions in three-fourteen.md."""
from itertools import combinations, permutations
from local_thirteen import verify
from seven_fourteen import subsets

G = frozenset(range(14))
U = frozenset(range(11))
D = frozenset(range(8))
H, X, O = U-D, G-U, G-D
C, SYMBOLS = range(4), range(5)


def fields():
    for k in range(5, 10):
        for s in subsets(G if k <= 7 else U, k):
            for c in SYMBOLS:
                yield s, c
    for b in subsets(U, 3):
        yield b, 'four'
    for r in subsets(U, 2):
        for t in [2, 3]:
            yield r, ('degree', t)
    for r in subsets(O, 2):
        for c in C:
            yield r, ('uses', c)


numbers = {entry: i for i, entry in enumerate(fields(), 1)}


def v(s, c):
    return numbers[s, c]


def word(r, i, c):
    return v((O-r) | {i}, c)


def inputs():
    for s in subsets(G, 5):
        yield [v(s, c) for c in SYMBOLS]
        for c, d in combinations(SYMBOLS, 2):
            yield [-v(s, c), -v(s, d)]
        if len(s & D) >= 4:
            yield [-v(s, 4)]
    for c in C:
        yield [v(s, c) for s in subsets(D, 5)]

    for k in range(6, 10):
        for s in subsets(G if k <= 7 else U, k):
            for x in s:
                for c in SYMBOLS:
                    if c < 4 or x in U:
                        yield [-v(s-{x}, c), v(s, c)]
            if k == 7 and 0 in s:
                for c in SYMBOLS:
                    yield [-v(s, c), -v(G-s, c)]
            if k >= 7 and s <= U:
                for colors in combinations(SYMBOLS, 5 if k == 9 else 4):
                    clause = [-v(s, c) for c in colors]
                    if k == 8:
                        clause.append(v(U-s, 'four'))
                    yield clause

    for r in subsets(U, 2):
        for t in [2, 3]:
            for a in subsets(U-r, t):
                yield [-v(r | {x}, 'four') for x in a] + [v(r, ('degree', t))]
    for b in subsets(U, 3):
        for p, q in permutations(subsets(b, 2), 2):
            yield [-v(b, 'four'), -v(p, ('degree', 3)), -v(q, ('degree', 2))]

    for r in subsets(O, 2):
        for c in C:
            for i in D:
                yield [-word(r, i, c), v(r, ('uses', c))]
                for h in r & H:
                    yield [-word(r, i, c), -v((D-{i}) | {h}, c)]
        for triple in combinations(C, 3):
            yield ([word(r, i, 4) for i in D]
                   + [-v(r, ('uses', c)) for c in triple])

    # An ordinary exception or a singleton on one of the two
    # designated points, using the path i,a,b,c,j.
    for a, b, c in permutations(H):
        for i, j in permutations(D, 2):
            ends = [v(t | {a, c}, 4) for t in subsets(D-{i, j}, 3)]
            mid = [v(t | {b, x}, 4) for x in X for t in subsets(D, 3)]
            left = [v(t | {a, x}, 4) for x in X for t in subsets(D-{i}, 3)]
            yield ends + mid + left


def fixed(case):
    if case.endswith('A'):
        case = case[:-1]
        r = frozenset([8, 9])
        for p in subsets(H, 2):
            for i in D:
                yield [-word(p, i, 4)]
    else:
        r = frozenset([8, 11])
    letters = [c for c, length in enumerate(case) for _ in range(int(length))]
    for i, c in enumerate(letters):
        yield [word(r, i, c)]


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    common = {tuple(sorted(cl)) for cl in inputs()}
    for branch in ['53A', '44A', '511', '52', '43']:
        units = {tuple(cl) for cl in fixed(branch)}
        verify('three-fourteen-' + branch, lambda c: c in units or tuple(sorted(c)) in common)

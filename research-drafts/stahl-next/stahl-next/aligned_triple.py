"""Certify the last aligned triple. See Aligned-Triple.md."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path
import tempfile

from square_cases import Formula, replay


TOP = (1 << 12) - 1
X, K, Y, J = 7, 56, 1984, 2048
COLORS = (1, 2, 3)


def bits(z):
    return [1 << i for i in range(12) if z >> i & 1]


def subsets(z, k):
    return [sum(row) for row in combinations(bits(z), k)]


def profiles():
    """Three subsets of five indices, each of size at most two."""
    seen = set()
    masks = [v for v in range(32) if v.bit_count() <= 2]
    for row in combinations_with_replacement(masks, 3):
        if row in seen or sum(v.bit_count() for v in row) < 3:
            continue
        for p in permutations(range(5)):
            seen.add(tuple(sorted(
                sum(1 << p[i] for i in range(5) if v >> i & 1)
                for v in row)))
        yield row


def partial_coloring(max_degree):
    f = Formula()

    def color(z, c):
        return f.var('color', z, c)

    def palette(z, c):
        return f.var('palette', z, c)

    def miss(z):
        return color(z, 0)

    def active(z):
        return f.var('active', z)

    def inactive(z):
        return f.var('inactive', z)

    for z in subsets(TOP, 6):
        f.add(*(palette(z, c) for c in COLORS))
        for c in COLORS:
            row = [color(z ^ x, c) for x in bits(z)]
            f.add(-palette(z, c), *row)
            for w in row:
                f.add(-w, palette(z, c))
            if z < (TOP ^ z):
                f.add(-palette(z, c), -palette(TOP ^ z, c))

    for z in subsets(TOP, 5):
        row = [color(z, c) for c in range(4)]
        f.add(*row)
        for a, b in combinations(row, 2):
            f.add(-a, -b)
        v = TOP ^ z
        a, b = active(z), inactive(z)
        f.add(-miss(z), a, b)
        f.add(-a, miss(z))
        f.add(-b, miss(z))
        f.add(-a, -b)
        if max_degree is not None:
            count = f.counts([inactive(q) for q in subsets(v, 5)], max_degree+1)
            f.add(-b, -count[max_degree])

        # A rainbow triangle forces an active miss.
        for r, s, t in combinations(bits(v), 3):
            for c, d, e in permutations(COLORS):
                f.add(a, -color(v ^ r ^ s, c), -color(v ^ r ^ t, d),
                      -color(v ^ s ^ t, e))

        for x in bits(v):
            for c, d in combinations(COLORS, 2):
                f.add(-a, -palette(z | x, c), -palette(z | x, d))
        for x, y in combinations(bits(v), 2):
            same = f.var('same', z, x, y)
            f.add(-a, -miss(v ^ x ^ y), same)
            for r in bits(z):
                f.add(-a, -miss(z ^ r ^ x), -miss(z ^ r ^ y), same)
            for c in COLORS:
                f.add(-same, -palette(z | x, c), palette(z | y, c))
    return f, color, palette, miss, active, inactive


def triple_formula(rows):
    f, color, palette, miss, active, inactive = partial_coloring(3)
    f.add(inactive(Y))
    for x in bits(X):
        for c in COLORS:
            p = palette(Y | x, c)
            f.add(p if c == 1 else -p)
    for a in bits(K):
        base = X | (K ^ a)
        f.add(inactive(base))
        f.add(palette(Y | a, 3))
        f.add(palette(base | a, 3))
        f.add(palette(base | J, 2))
        for x in bits(X):
            f.add(color(base ^ x ^ J, 2))
            f.add(color(base ^ x ^ a, 3))

    choices = []
    for row in rows:
        z = f.var('profile', *row)
        choices.append(z)
        for mask, a in zip(row, bits(K)):
            base = X | (K ^ a)
            for i, y in enumerate(bits(Y)):
                if mask >> i & 1:
                    f.add(-z, inactive(Y ^ y ^ a))
                    f.add(-z, palette(base | y, 3))
                else:
                    f.add(-z, color(Y ^ y ^ J, 2))
                    f.add(-z, color(Y ^ y ^ a, 3))
                    for c in COLORS:
                        p = palette(base | y, c)
                        f.add(-z, p if c == 1 else -p)
    f.add(*choices)
    # Put the bases, exchange cells, and layers first in the counter.
    order = [Y] + [X | (K ^ a) for a in bits(K)]
    for x in bits(X):
        for y in bits(Y):
            order.append(Y ^ x ^ y)
            order.extend(X ^ x ^ K ^ a ^ y for a in bits(K))
    for x in bits(X):
        for p in subsets(Y, 2):
            order.append(X ^ x ^ Y ^ p)
            order.extend(x ^ p ^ K ^ a for a in bits(K))
            order.extend(X ^ x ^ p ^ a for a in bits(K))
            order.extend(x ^ Y ^ p ^ a for a in bits(K) + [J])
    order.extend(sorted(set(subsets(TOP, 5)) - set(order)))
    assert sorted(order) == sorted(subsets(TOP, 5))
    f.at_most([miss(z) for z in order], 89)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    rows = list(profiles())[args.start:args.stop]
    with tempfile.TemporaryDirectory() as folder:
        f = triple_formula(rows)
        print('profiles', len(rows), 'variables', len(f.names),
              'clauses', len(f.clauses), flush=True)
        print(replay(f, Path(folder)/'triple.cnf', args.solver, args.checker))


if __name__ == '__main__':
    main()

"""Small integer bound and the isolated case of Terminal-322.md."""
import argparse
from fractions import Fraction
from itertools import product
from math import comb, prod
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, partial_coloring, subsets
from square_cases import replay


S = (3, 2, 2)


def options(s, b):
    n = comb(s+b, b)
    d = s+b*(s-1)
    closed = (b+1)**2 if s == 3 else n
    return [(f, d, max(0, closed-f)) for f in range(b+1, n+1)]


def lower_bound(b, rows):
    r = 5 - sum(b)
    f, d, g = zip(*rows)
    m = prod(f)
    h = m + sum(g[i]*m//f[i] for i in range(3))
    q = [g[i]*prod(d)//d[i] for i in range(3)]
    o = r*prod(d)
    k = min(sum(Fraction(c[i]*m*S[i], b[i]+1) for i in range(3))
            for c in product(range(r+1), repeat=3)
            if sum(c) == r and all(c[i]+b[i] <= 4 for i in range(3)))
    h_profile = (*b, r)
    counts = {h_profile: h}
    def insert(a, t):
        counts[a] = max(counts.get(a, 0), t)

    for i in range(3):
        profile = tuple(S[j]-1+(i == j) for j in range(3))
        insert((*profile, 0), q[i])
    insert((2, 1, 1, 1), o)
    # The k sites may be spread over three profiles. Count only the
    # excess over previously counted sites in their union.
    overlap = 0
    for i in range(3):
        profile = tuple(b[j]+(i == j) for j in range(3))
        overlap += counts.get((*profile, r-1), 0)
    return sum(counts.values()) + max(0, k-overlap)


def table():
    for b in product(range(5), repeat=3):
        if sum(b) > 5 or b[1] < b[2]:
            continue
        cases = product(*(options(s, t) for s, t in zip(S, b)))
        left = [rows for rows in cases if lower_bound(b, rows) < 90]
        if left:
            print(b, len(left), tuple(min(row[0] for row in col)
                                      for col in zip(*left)), flush=True)


def isolated():
    f, color, palette, miss, active, inactive = partial_coloring(None)
    c = 31
    u = TOP ^ c
    v = bits(u)
    groups = [v[:3], v[3:5], v[5:]]
    f.add(active(c))
    for i in range(3):
        for y in groups[i]:
            f.add(palette(c | y, i+1))
        for y, z in product(groups[(i+1) % 3], groups[(i+2) % 3]):
            f.add(color(u ^ y ^ z, i+1))
    for triple in product(*groups):
        b = u ^ sum(triple)
        for x in bits(c):
            f.add(inactive(b | x))

    opts = []
    for counts in product(range(5), repeat=3):
        if sum(counts) != 5 or counts[1] < counts[2]:
            continue
        a = f.var('case', *counts)
        opts.append(a)
        for i in range(3):
            assigned = bits(c)[sum(counts[:i]):sum(counts[:i+1])]
            for y in groups[i]:
                for x in bits(c):
                    z = c ^ x ^ y
                    f.add(-a, inactive(z) if x in assigned else color(z, i+1))
    f.add(*opts)
    order = sorted(subsets(TOP, 5), key=lambda z:
                   (min((z & c).bit_count(), (z & u).bit_count()), z & u))
    f.at_most([miss(z) for z in order], 89)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--table-only', action='store_true')
    args = parser.parse_args()
    table()
    if args.table_only:
        return
    with tempfile.TemporaryDirectory() as folder:
        f = isolated()
        print('variables', len(f.names), 'clauses', len(f.clauses), flush=True)
        print(replay(f, Path(folder)/'isolated.cnf', args.solver, args.checker))


if __name__ == '__main__':
    main()

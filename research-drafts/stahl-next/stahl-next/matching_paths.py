"""At most one change between complementary transversals. See Matching-Paths.md."""
import argparse
from math import comb
from itertools import combinations
from pathlib import Path
import tempfile

from square_cases import Formula, replay


def bits(u):
    while u:
        x = u & -u
        yield x
        u ^= x


def formula(n, test):
    f = Formula()
    top = (1 << (2*n))-1
    pairs = [3 << (2*j) for j in range(n)]
    trans = [sum(1 << (2*j + (x >> j & 1)) for j in range(n))
             for x in range(1 << n)]
    colors = {}
    for part in combinations(bits(top), n):
        u = sum(part)
        if test != 'thin' or sum((u & e) == e for e in pairs) <= 1:
            colors[u] = f.var('color', u)
    f.add(colors[trans[0]])
    if test == 'circle':
        starts = [trans[(1 << j)-1] for j in range(n)]
        for u, c in colors.items():
            f.add(-c, -colors[u ^ top])
            f.add(c, colors[u ^ top])
    else:
        starts = trans
        for j in range(n-1):
            f.add(-colors[trans[1 << j]], colors[trans[2 << j]])

    def good(x):
        return f.var('good', min(x, x ^ top))

    for x in starts:
        reach = {u: f.var('reach', x, u) for u in colors}
        f.add(reach[x])
        if test == 'thin':
            f.add(-reach[x ^ top])
        for u, c in colors.items():
            for i in bits(u & ~x):
                for j in bits(x & ~u):
                    v = u ^ i ^ j
                    if v not in colors:
                        continue
                    f.add(-reach[v], -colors[v], -c, reach[u])
                    f.add(-reach[v], colors[v], c, reach[u])
                    if test == 'circle':
                        f.add(-reach[v], -reach[u ^ top])
                    elif x < (x ^ top):
                        z = f.var('reach', x ^ top, u)
                        if test == 'thin':
                            f.add(-reach[v], -z)
                        else:
                            f.add(-reach[v], -z, good(x))
    if test == 'density':
        t = n // 2
        bound = (comb(2*t, t) << (n % 2)) // 2
        f.add(-good(trans[0]))
        f.at_most([good(x) for x in trans if x < (x ^ top)], bound-1)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('test', choices=('thin', 'density', 'circle'))
    parser.add_argument('limit', type=int)
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for n in range(1, args.limit+1):
            f = formula(n, args.test)
            print(n, len(f.names), len(f.clauses), flush=True)
            print(replay(f, Path(folder)/'match.cnf', args.solver, args.checker),
                  flush=True)
            del f


if __name__ == '__main__':
    main()

"""Four markers, two fixed exchanges, one quadratic neighbor. See Four-Free-Markers.md."""
import argparse
from itertools import combinations
from pathlib import Path
import tempfile

from matching_paths import bits
from square_cases import Formula, replay


def formula():
    f = Formula()
    full = (1 << 12) - 1
    colors = {sum(t): f.var('color', sum(t))
              for t in combinations(bits(full), 6)}

    def root(x):
        return 5 | sum(1 << (4+2*i+((x >> i) & 1)) for i in range(4))

    for x in range(16):
        start = root(x)
        sign = -1 if x.bit_count() % 2 == 0 else 1
        f.add(sign * colors[start])
        reach = {u: f.var('reach', x, u) for u in colors if u != (full ^ start)}
        f.add(reach[start])
        for u in reach:
            if (u & ~start).bit_count() == 5:
                f.add(-reach[u])
            for i in bits(u & ~start):
                for j in bits(start & ~u):
                    v = u ^ i ^ j
                    f.add(-reach[v], -sign * colors[u], reach[u])

    g = [colors[root(x) ^ 3] for x in range(16)]
    for i in (1, 2, 4, 8):
        for b in (0, i):
            f.parity(0, *(g[x] for x in range(16) if (x & i) == b))
    f.add(-g[0])
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    f = formula()
    print(len(f.names), len(f.clauses), flush=True)
    with tempfile.TemporaryDirectory() as folder:
        print(replay(f, Path(folder)/'four.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

"""Eight free points and additional checkerboard pairs. See Marker-Roots.md."""
import argparse
from itertools import combinations
from pathlib import Path
import tempfile

from matching_paths import bits
from square_cases import Formula, replay


class FileFormula(Formula):
    """Write each clause immediately. Only variable numbers stay in memory."""

    def __init__(self, path):
        super().__init__()
        self.path = path
        self.count = 0
        self.out = path.open('w', encoding='ascii')
        self.out.write(' ' * 72 + '\n')

    def add(self, *lits):
        self.count += 1
        self.out.write(' '.join(map(str, lits)) + ' 0\n')

    def dimacs(self, path):
        assert self.path == path
        self.out.seek(0)
        self.out.write(f'p cnf {len(self.names)} {self.count}'.ljust(72))
        self.out.close()


def formula(r, side, path=None):
    f = Formula() if path is None else FileFormula(path)
    m = r + 4
    top = (1 << (2*m)) - 1
    colors = {sum(t): f.var('color', sum(t))
              for t in combinations(bits(top), m)}
    first = 0b00001111
    second = 0b00110011

    def marker(x):
        return sum(1 << (8+2*i+((x >> i) & 1)) for i in range(r))

    roots = {first | marker(x): (-1)**x.bit_count()
             for x in range(1 << r)}
    roots[second | marker(0)] = side
    for root, sign in roots.items():
        f.add(sign*colors[root])
        f.add(-sign*colors[root ^ top])
        # At each endpoint record the reachable monochromatic vertices.
        left = {x: f.var(root, 0, x) for x in colors}
        right = {x: f.var(root, 1, x) for x in colors}
        f.add(left[root])
        f.add(right[root ^ top])
        for x in colors:
            d = (x & ~root).bit_count()
            if d == m-2:
                f.add(-left[x])
            if d == 2:
                f.add(-right[x])
            for i in bits(root & ~x):
                for j in bits(x & ~root):
                    y = x ^ i ^ j
                    if d <= m-2:
                        f.add(-left[y], -sign*colors[x], left[x])
                    if d >= 3:
                        f.add(-right[x], sign*colors[y], right[y])
                    if 3 <= d <= m-2:
                        f.add(-left[y], -right[x])
    return f


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--limit', type=int, default=4)
    p.add_argument('--first', type=int, default=1)
    p.add_argument('--solver', default='cadical')
    p.add_argument('--checker', default='./square_rup')
    args = p.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for r in range(args.first, args.limit+1):
            for side in (1, -1):
                path = Path(folder)/'roots.cnf'
                f = formula(r, side, path)
                print(r, side, len(f.names), f.count, flush=True)
                print(replay(f, path, args.solver, args.checker),
                      flush=True)
                del f


if __name__ == '__main__':
    main()

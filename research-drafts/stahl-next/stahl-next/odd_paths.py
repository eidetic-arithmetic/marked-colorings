"""Monochromatic shortest paths in products of odd layers. See Odd-Paths.md."""
import argparse
from itertools import combinations, product
from pathlib import Path
import tempfile

from matching_paths import bits
from square_cases import Formula, replay


def partitions(n, top):
    if n == 0:
        yield ()
    for k in range(min(n, top), 0, -1):
        for rest in partitions(n-k, k):
            yield (k,) + rest


def pin(f, blocks, counts):
    # Apply induction after setting aside one choice and one omission
    # in the smallest block. List the departing and arriving points
    # within each block in their order on that path.
    sizes = counts[:-1] + (counts[-1]-1,)
    stages = []
    for b, k, r in zip(blocks, counts, sizes):
        pts = list(bits(b))
        x = sum(pts[:k])
        path = [x]
        for j in range(r):
            x ^= pts[j] | pts[k+j]
            path.append(x)
        stages.append(path)
    for a in product(*(range(r+1) for r in sizes)):
        x = sum(row[j] for row, j in zip(stages, a))
        u = f.var('pin', a)
        f.add(-u, f.var('color', x))
        if a == sizes:
            f.add(u)
        if any(a):
            f.add(-u, *(f.var('pin', a[:i]+(j-1,)+a[i+1:])
                        for i, j in enumerate(a) if j))
        # Equal blocks of size three still in the path can be sorted.
        if any(t == s == 1 and r1 == r2 == 1 and i < j
               for (t, r1, i), (s, r2, j) in zip(
                   zip(counts, sizes, a), zip(counts[1:], sizes[1:], a[1:]))):
            f.add(-u)


def formula(counts):
    f = Formula()
    blocks = []
    lo = 0
    for r in counts:
        blocks.append(((1 << (2*r+1))-1) << lo)
        lo += 2*r+1
    choices = [[sum(a) for a in combinations(bits(b), k)]
               for b, k in zip(blocks, counts)]
    colors = {sum(a): f.var('color', sum(a)) for a in product(*choices)}
    pin(f, blocks, counts)
    full = sum(blocks)
    for y, c in colors.items():
        # A mask records the used points. When all but one point of a
        # block have been used, mark the entire block as unavailable.
        states = []
        for b, k in zip(blocks, counts):
            inside, outside = list(bits(y & b)), list(bits(b & ~y))
            states.append([sum(a)+sum(d) for j in range(k)
                           for a in combinations(inside, j)
                           for d in combinations(outside, j)] + [b])
        for t in product(*states):
            used = sum(t)
            u = f.var('reach', y, used)
            if not used:
                f.add(u)
            if used == full:
                f.add(-u)
                continue
            for b, v in zip(blocks, t):
                free = b ^ v
                for i in bits(y & free):
                    for j in bits(free & ~y):
                        z = y ^ i ^ j
                        w = used | (free if free.bit_count() == 3 else i | j)
                        q = f.var('reach', z, w)
                        f.add(-u, -c, -colors[z], q)
                        f.add(-u, c, colors[z], q)
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--limit', type=int, default=5)
    parser.add_argument('--first', type=int, default=1)
    parser.add_argument('--shape', type=int, nargs='+')
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    shapes = ([tuple(args.shape)] if args.shape else
              (p for n in range(args.first, args.limit+1) for p in partitions(n, n)))
    with tempfile.TemporaryDirectory() as folder:
        for shape in shapes:
            f = formula(shape)
            print(shape, len(f.names), len(f.clauses), flush=True)
            print(replay(f, Path(folder)/'odd.cnf', args.solver, args.checker),
                  flush=True)
            del f


if __name__ == '__main__':
    main()

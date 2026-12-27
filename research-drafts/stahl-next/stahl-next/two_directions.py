"""Check the four implications of Two-Directions.md on one block."""
import argparse
from pathlib import Path
import tempfile

from square_cases import Formula, replay


def bits(x):
    while x:
        i = x & -x
        yield i
        x ^= i


def formula(n):
    f = Formula()
    N = 1 << n
    D = N-1
    unit = f.var('unit')
    f.add(unit)

    # Color one is blue. Layer a + 2b records the two distinguished bits.
    def color(l, x, i):
        if l >= 2:
            return -color(l ^ 3, x ^ D, i)
        return f.var('edge', l, x & ~i, i)

    def red(l, x, S):
        if not S:
            return unit
        return f.var('red', l, min(x, x ^ S), S)

    def sorted_path(l, x, S):
        if not S:
            return unit
        if l >= 2:
            return sorted_path(l ^ 3, x ^ D ^ S, S)
        return f.var('sorted', l, x, S)

    for x in range(N):
        for l in range(4):
            for S in range(1, N):
                for i in bits(S):
                    h = color(l, x, i)
                    f.add(h, -red(l, x ^ i, S ^ i), red(l, x, S))
                    f.add(h, -sorted_path(l, x ^ i, S ^ i), sorted_path(l, x, S))
                # A blue path is already sorted.
                f.add(-red(l ^ 3, x ^ D, S), sorted_path(l, x, S))

    # Indices in order are A_0, B_0, A_1, B_1. Reverse and
    # complement the two literals to start every test with A.
    def arc(i, j, x, y):
        if i & 1:
            return arc(j ^ 2, i ^ 2, y ^ D, x ^ D)
        return f.var('arc', i, j, x, y)

    for i in [0, 2]:
        for j in [1, 3]:
            l = i + j//2
            for x in range(N):
                for y in range(N):
                    f.add(-sorted_path(l, x, x ^ y),
                          -red(l ^ 1, x, D ^ x ^ y), arc(i, j, x, y))

    # Split each word into two halves through y. A label at x
    # separates the starts of the first word from the complements
    # of the starts of the second.
    for s in [0, 2]:
        a, b, c, d, e = [i ^ s for i in [0, 1, 0, 3, 2]]
        for x in range(N):
            for y in range(N):
                u = f.var('first', s, x, y)
                v = f.var('last', s, x, y)
                for z in range(N):
                    f.add(-arc(a, b, x, z), -arc(b, c, z, y), u)
                    f.add(-arc(c, d, y, z), -arc(d, e, z, x ^ D), v)
                tag = -f.var('tag', x ^ D) if s else f.var('tag', x)
                f.add(-u, -v, tag)

    # Flip both distinguished bits to interchange the two tests
    # if necessary, then permute directions in the block.
    f.add(f.var('tag', 0))
    for i in range(n-1):
        f.add(-color(0, 0, 1 << i), color(0, 0, 1 << (i+1)))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--limit', type=int, default=4)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for n in range(1, args.limit+1):
            f = formula(n)
            print(n, len(f.names), len(f.clauses), flush=True)
            print(replay(f, Path(folder)/'block.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

"""The nine-point tests and two exceptional arrays in Triple-Block.md."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, subsets, partial_coloring
from square_cases import Formula, replay


U, X, K = 511, 480, TOP ^ 511
SITES = subsets(U, 4)


def arrays():
    """One orbit for each nonempty union of allowed rectangles of low cost."""
    for a in (3, 4):
        p = (1 << a)-1
        q = 31 ^ p
        rows = [0] + [t for t in range(32) if t.bit_count() >= 2 and
                      (not t & p or not t & q)]
        perms = [i+j for i in permutations(range(a))
                 for j in permutations(range(a, 5))]
        seen = set()
        for e in combinations_with_replacement(rows, 4):
            if not any(e) or e in seen:
                continue
            if 1 + sum(r.bit_count()*(1+(5-a if r & p else a)) for r in e) >= 30:
                continue
            if any(not any(i != j and s & bit and (s & r).bit_count() >= 2
                           for j, s in enumerate(e))
                   for i, r in enumerate(e) for bit in bits(r)):
                continue
            for perm in perms:
                seen.add(tuple(sorted(
                    sum(1 << perm[i] for i in range(5) if r >> i & 1)
                    for r in e)))
            yield a, e


def groups(a, e):
    p = (1 << a)-1
    q = 31 ^ p
    holes, free = {X}, set()
    for x, r in zip(bits(X), e):
        for z, s in zip(bits(X), e):
            if x < z:
                for pair in subsets(r & s, 2):
                    free.add(X ^ x ^ z ^ pair)
        for y in bits(r):
            holes.add(X ^ x ^ y)
            for v in bits(q if y & p else p):
                holes.add(31 ^ y ^ v ^ x)
    assert not holes & free and len(holes) < 30
    return holes, free


def projected(a, e, holes, free):
    p = (1 << a)-1
    f = Formula()

    def c(z, i):
        return f.var('color', z, i)

    for z in SITES:
        f.add(c(z, 0), c(z, 1), c(z, 2))
        for i, j in combinations(range(3), 2):
            f.add(-c(z, i), -c(z, j))
        for v in subsets(U ^ z, 4):
            if v > z:
                for i in (1, 2):
                    f.add(-c(z, i), -c(v, i))
    for x, r in zip(bits(X), e):
        for y in bits(31):
            z = X ^ x ^ y
            i = 1 if y & p else 2
            f.add(-c(z, 3-i))
            if r and bool(y & p) != bool(r & p):
                f.add(c(z, i))
    for z in sorted(holes):
        f.add(c(z, 0))
    f.at_most([c(z, 0) for z in SITES if z not in holes | free], 29-len(holes))
    return f


def original(a, holes):
    p = (1 << a)-1
    f, color, palette, miss, active, inactive = partial_coloring(None)
    # Drop the nonblank six-set hypothesis of the source formula.
    coverage = {tuple(palette(s, i) for i in (1, 2, 3)) for s in subsets(TOP, 6)}
    f.clauses = [clause for clause in f.clauses if clause not in coverage]
    for w in bits(K):
        f.add(active(X | w))
        for y in bits(31):
            f.add(palette(X | w | y, 1 if y & p else 2))
        for v in bits(K ^ w):
            f.add(palette(X | w | v, 3))
            for z in bits(X):
                f.add(color(X ^ z ^ w ^ v, 3))
        for z in sorted(holes - {X}):
            f.add(inactive(z | w))
    order = sorted(subsets(TOP, 5), key=lambda z:
                   (abs((z & K).bit_count()-1), z & U))
    f.at_most([miss(z) for z in order], 89)
    return f


def mode(e, free):
    if len(free) <= 2:
        return 'outer'
    if e in ((0, 15, 15, 15), (7, 7, 7, 7)):
        return 'original'
    return 'projected'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--only', choices=['original', 'projected', 'outer'])
    args = parser.parse_args()
    counts = {}
    with tempfile.TemporaryDirectory() as folder:
        for index, (a, e) in enumerate(arrays()):
            holes, free = groups(a, e)
            branch = mode(e, free)
            if args.only and args.only != branch:
                continue
            key = (a, branch)
            counts[key] = counts.get(key, 0) + 1
            if branch == 'outer':
                continue
            if branch == 'projected':
                f = projected(a, e, holes, free)
            else:
                f = original(a, holes)
            print(index, a, e, len(holes), len(free), branch,
                  len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'block.cnf', args.solver, args.checker),
                  flush=True)
    print(counts)


if __name__ == '__main__':
    main()

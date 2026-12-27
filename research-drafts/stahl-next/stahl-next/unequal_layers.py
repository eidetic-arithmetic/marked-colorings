"""Crossings with a common eligible color of unequal sizes."""
import argparse
from itertools import product
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, partial_coloring, subsets
from square_cases import replay
from single_tip import C, D, X, I, J, K


def profiles(same):
    for a in range(1, 4):
        for b in range(a+1, 5):
            for s in range(2, 7-a):
                for h in range(2, 7-b):
                    if same:
                        p, q = 7-a-s, 7-b-h
                        if p == q or tuple(sorted((p, q))) < (a, b):
                            continue
                    yield a, b, s, h


def layers(a, b, s, h, same):
    f, color, palette, miss, active, inactive = partial_coloring(None)
    coverage = {tuple(palette(z, i) for i in (1, 2, 3)) for z in subsets(TOP, 6)}
    f.clauses = [clause for clause in f.clauses if clause not in coverage]
    left, right = bits(C ^ X), bits(D ^ X)
    p = I | sum(right[:s-1])
    q = (I if same else J) | sum(left[:h-1])
    block = K | sum(left[5-b:]) | sum(right[5-a:])
    sides = [(C, D, p, TOP & ~(C | p | block), 1, I, left, h),
             (D, C, q, TOP & ~(D | q | block), 1 if same else 2,
              I if same else J, right, s)]
    for c, d, first, second, label, tip, side, o in sides:
        x = c & ~block
        for part in subsets(block, (c & block).bit_count()):
            base = x | part
            f.add(active(base))
            for group, i in ((first, label), (second, 3-label), (block ^ part, 3)):
                for t in bits(group):
                    f.add(palette(base | t, i))
            for z in bits(x):
                for t in bits(block ^ part):
                    f.add(color(base ^ z ^ t, 3))
            for z in bits(part):
                for t in bits(first | second):
                    f.add(color(base ^ z ^ t, label if t & first else 3-label))
            for t, v in product(bits(first), bits(second)):
                f.add(color(TOP ^ base ^ t ^ v, 3))
            for t, v in product(bits(first | second), bits(block ^ part)):
                f.add(color(TOP ^ base ^ t ^ v, 3-label if t & first else label))

    opts = []
    for u, w, r, t in product(range(1, h+1), range(1, s+1), range(h), range(s)):
        if r > h-u or t > s-w:
            continue
        case = f.var('case', u, w, r, t)
        opts.append(case)

        def require(lit):
            f.add(-case, lit)

        for idx, (c, d, first, second, label, tip, side, o) in enumerate(sides):
            n, holes = (u, r) if not idx else (w, t)
            other = J if label == 1 else I
            zset = sum(side[:n-1]) | X
            suffix = sum(side[o-1:]) & ~block
            blank = sum(side[n-1:n-1+holes])
            middle = sum(side[n-1+holes:o-1])
            own, rest = (middle, suffix) if same else (suffix, middle)
            assert zset | own | blank | rest == c & ~block
            for y in bits(c & ~block):
                if y & zset:
                    require(active(d ^ X ^ y))
                    require(color(c ^ y ^ tip, label))
                elif y & own:
                    require(color(d ^ X ^ y, label))
                    require(active(c ^ y ^ tip))
                elif y & blank:
                    require(inactive(d ^ X ^ y))
                    require(inactive(c ^ y ^ (tip if same else other)))
                else:
                    require(color(d ^ X ^ y, 3-label))
                    require(active(c ^ y ^ other))
                for v in bits(first | second):
                    site = c ^ y ^ v
                    if y & rest or (not same and y & blank):
                        require((active(site) if same else miss(site))
                                if v & second else color(site, label))
                    elif v & second:
                        require(color(site, 3-label))

    f.add(*opts)
    order = sorted(subsets(TOP, 5), key=lambda z:
                   ((z & block).bit_count(), min((z & C).bit_count(), (z & D).bit_count())))
    f.at_most([miss(z) for z in order], 89)
    return f, len(opts)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--only', choices=['mixed', 'same'])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for branch in ('same', 'mixed'):
            if args.only and args.only != branch:
                continue
            for pr in profiles(branch == 'same'):
                f, cases = layers(*pr, branch == 'same')
                print(branch, pr, cases, len(f.names), len(f.clauses),
                      replay(f, Path(folder)/'unequal.cnf', args.solver, args.checker),
                      flush=True)


if __name__ == '__main__':
    main()

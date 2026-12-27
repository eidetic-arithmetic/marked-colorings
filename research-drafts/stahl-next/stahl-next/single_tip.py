"""Crossings with the same singleton color. See Single-Tip.md."""
import argparse
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import tempfile

from aligned_triple import TOP, bits, partial_coloring, subsets
from square_cases import replay


C, D, X = 31, 481, 1
I, J, K = 512, 1024, 2048


def crossing(s, h, same=False):
    f, color, palette, miss, active, inactive = partial_coloring(None)
    coverage = {tuple(palette(z, i) for i in (1, 2, 3)) for z in subsets(TOP, 6)}
    f.clauses = [clause for clause in f.clauses if clause not in coverage]

    left, right = bits(C ^ X), bits(D ^ X)
    p = I | sum(right[:s-1])
    q = (I if same else J) | sum(left[:h-1])
    for c, r, b in ((C, p, TOP ^ C ^ p ^ K), (D, q, TOP ^ D ^ q ^ K) if same else (D, TOP ^ D ^ q ^ K, q)):
        f.add(active(c))
        for group, label in ((r, 1), (b, 2), (K, 3)):
            for t in bits(group):
                f.add(palette(c | t, label))
        for z in bits(c):
            f.add(color(c ^ z ^ K, 3))
        for t in bits(r | b):
            f.add(color(TOP ^ K ^ c ^ t, 2 if t & r else 1))
        for t, v in product(bits(r), bits(b)):
            f.add(color(TOP ^ c ^ t ^ v, 3))

    opts = []
    for u, w, a, b in product(range(1, h+1), range(1, s+1), range(h), range(s)):
        if a > h-u or b > s-w:
            continue
        if s == h and (u, a) > (w, b):
            continue
        case = f.var('case', u, w, a, b)
        opts.append(case)

        def require(lit):
            f.add(-case, lit)

        for c, d, first, second, l, tip, side, n, r, o in (
                (C, D, p, TOP ^ C ^ p ^ K, 1, I, left, u, a, h),
                (D, C, q, TOP ^ D ^ q ^ K, 1 if same else 2, I if same else J,
                 right, w, b, s)):
            other = J if l == 1 else I
            zset = sum(side[:n-1]) | X
            suffix = sum(side[o-1:])
            blank = sum(side[n-1:n-1+r])
            middle = sum(side[n-1+r:o-1])
            own, rest = (middle, suffix) if same else (suffix, middle)
            assert zset | own | blank | rest == c
            for y in bits(c):
                if y & zset:
                    require(active(d ^ X ^ y))
                    require(color(c ^ y ^ tip, l))
                elif y & own:
                    require(color(d ^ X ^ y, l))
                    require(active(c ^ y ^ tip))
                elif y & blank:
                    require(inactive(d ^ X ^ y))
                    require(inactive(c ^ y ^ (tip if same else other)))
                else:
                    require(color(d ^ X ^ y, 3-l))
                    require(active(c ^ y ^ other))
                for t in bits(first | second):
                    site = c ^ y ^ t
                    if y & rest or (not same and y & blank):
                        require((active(site) if same else miss(site))
                                if t & second else color(site, l))
                    elif t & second:
                        require(color(site, 3-l))

    f.add(*opts)
    order = sorted(subsets(TOP, 5), key=lambda z:
                   (bool(z & K), min((z & C).bit_count(), (z & D).bit_count())))
    f.at_most([miss(z) for z in order], 89)
    return f, len(opts)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--only', choices=['mixed', 'same', 'short'])
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        tests = [('mixed', s, h) for s, h in
                 combinations_with_replacement(range(2, 6), 2) if s < 5]
        tests += [('same', s, 5) for s in range(2, 5)]
        tests += [('short', s, h) for s, h in combinations(range(2, 5), 2)]
        for branch, s, h in tests:
            if args.only and branch != args.only:
                continue
            f, cases = crossing(s, h, branch in ('short', 'same'))
            print(branch, s, h, cases, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'cross.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

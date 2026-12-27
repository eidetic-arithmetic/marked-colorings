"""Terminal rows of an active layer. See Layer-Opposite.md."""
import argparse
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import tempfile

from triple_block import K, U, X, SITES, bits, subsets, original
from square_cases import Formula, replay


A, B = -2, -1
P, V = 15, 16
DIRECT = {2, 8, 13, 35, 36, 41, 63, 150, 151, 152, 153, 154,
          155, 156, 157, 160, 161}


def profiles():
    seen = set()
    for arr in combinations_with_replacement(range(-2, 16), 4):
        if arr[0] >= 0 or arr in seen:
            continue
        for perm in permutations(range(4)):
            seen.add(tuple(sorted(
                row if row < 0 else sum(1 << perm[i] for i in range(4) if row >> i & 1)
                for row in arr)))
        yield dict(zip(bits(X), arr))


def allowed(rows):
    for pair, added in product(subsets(X, 2), subsets(P, 2)):
        if any(rows[z] > 0 and rows[z] & added for z in bits(X ^ pair)):
            continue
        if any(rows[y] == A and rows[pair ^ y] != 0 for y in bits(pair)):
            continue
        if any(rows[y] > 0 and rows[y] & ~added and rows[pair ^ y] != B
               for y in bits(pair)):
            continue
        yield pair | added


def witnesses(rows, free):
    for site in sorted(free):
        if not any(rows[z] < 0 for z in bits(X & ~site)):
            continue
        if any(rows[x] == rows[y] and not site & x and site & y
               for x, y in combinations(bits(X), 2)):
            continue
        if any(all(bool(x & r) == bool(y & r) for r in rows.values() if r > 0)
               and not site & x and site & y for x, y in combinations(bits(P), 2)):
            continue
        yield site


def projected(rows, free):
    f = Formula()

    def c(z, i):
        return f.var('color', z, i)

    def m(z):
        return c(z, 0)

    for z in SITES:
        f.add(m(z), c(z, 1), c(z, 2))
        for i, j in combinations(range(3), 2):
            f.add(-c(z, i), -c(z, j))
        for q in subsets(U ^ z, 4):
            if q > z:
                for i in (1, 2):
                    f.add(-c(z, i), -c(q, i))
    holes = {X}
    roots = [(X, P)]
    for z, r in rows.items():
        t = X ^ z ^ V
        if r == A:
            holes.add(t)
            roots.append((t, P))
        elif r == B:
            f.add(-c(t, 1))
        else:
            f.add(c(t, 2))
        for a in bits(P):
            s, y = X ^ z ^ a, P ^ a ^ z
            if r == A:
                f.add(c(s, 1))
                f.add(c(y, 2))
            elif r == B:
                f.add(-c(s, 2))
                f.add(-m(t), c(s, 1))
                f.add(-c(t, 2), m(s))
                holes.add(y)
            else:
                holes.add(s)
                if a & r:
                    roots.append((s, P ^ z ^ a))
                    f.add(c(y, 1))
                else:
                    holes.add(y)
    if len(holes) >= 30:
        return None
    for z in sorted(holes):
        f.add(m(z))
    for base, p in roots:
        for a in bits(U ^ base):
            f.add(c(U ^ base ^ a, 2 if a & p else 1))
            for z in bits(base):
                f.add(-c(base ^ z ^ a, 2 if a & p else 1))
    loss = [m(z) for z in SITES if z not in holes | free]
    for z in sorted(free):
        l = f.var('loss', z)
        loss.append(l)
        f.add(-m(z), l, c(z, 3))
        if z < (X ^ P ^ z) and (X ^ P ^ z) in free:
            f.add(-c(z, 3), -c(X ^ P ^ z, 3))
    f.at_most(loss, 29-len(holes))
    return f


def direct(rows, choices):
    f = original(4, {X})

    def c(z, i):
        return f.var('color', z, i)

    def active(z):
        return f.var('active', z)

    def inactive(z):
        return f.var('inactive', z)

    f.add(*(c(site | 512, 3) for site in choices))
    for z, r in rows.items():
        if r == B:
            f.add(*(inactive(X ^ z ^ V ^ w) for w in bits(K)))
        for w in bits(K):
            t = X ^ z ^ V ^ w
            if r == A:
                f.add(active(t))
            elif r == B:
                f.add(inactive(t), c(t, 2))
            else:
                f.add(c(t, 2))
            for a in bits(P):
                s, y = X ^ z ^ a ^ w, P ^ a ^ z ^ w
                if r == A:
                    f.add(c(s, 1))
                    f.add(c(y, 2))
                elif r == B:
                    f.add(-inactive(t), c(s, 1))
                    f.add(-c(t, 2), inactive(s))
                    f.add(inactive(y))
                elif a & r:
                    f.add(active(s))
                    f.add(c(y, 1))
                else:
                    f.add(inactive(s))
                    f.add(inactive(y))
    if all(r == B for r in rows.values()):
        # Each row has 12 fixed inactive Y sites. Above each w there
        # is one miss at T or four at S. X costs three more.
        block = {X}
        variable = []
        for z in rows:
            block.add(X ^ z ^ V)
            variable += [c(X ^ z ^ V ^ w, 2) for w in bits(K)] * 3
            for a in bits(P):
                block.add(P ^ a ^ z)
                block.add(X ^ z ^ a)
        outside = [c(t, 0) for t in subsets(U | K, 5)
                   if (t & K).bit_count() != 1 or t & U not in block]
        f.at_most(variable + outside, 26)
    return f


def crossing():
    f = original(4, {X})
    f.add(*(f.var('color', 387 | u, 3) for u in bits(K)))
    for z in bits(X):
        t = X ^ z ^ V ^ 512
        f.add(f.var('color', t, 2 if z == 64 else 0))
        if z in (128, 256):
            f.add(f.var('inactive', t))
        for a in bits(P):
            s = X ^ z ^ a ^ 512
            if z != 64 or a == 4:
                f.add(f.var('color', s, 1))
            elif a & 3:
                f.add(f.var('inactive', s))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--only', choices=['projected', 'direct', 'crossing'])
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/'terminal.cnf'

        def verify(f):
            return replay(f, path, args.solver, args.checker)

        if args.only in (None, 'crossing'):
            print('crossing', verify(crossing()), flush=True)
        if args.only == 'crossing':
            return
        counts = {}
        for index, rows in enumerate(list(profiles())[args.start:args.stop], args.start):
            free = set(allowed(rows))
            choices = list(witnesses(rows, free))
            if not any(any(rows[z] < 0 for z in bits(X & ~w)) for w in free):
                branch = 'no witness'
            else:
                assert choices
                f = projected(rows, free)
                branch = ('holes' if f is None else
                          'direct' if index in DIRECT else 'projected')
            counts[branch] = counts.get(branch, 0) + 1
            if branch not in ('projected', 'direct') or args.only not in (None, branch):
                continue
            if branch == 'direct':
                f = direct(rows, choices)
            print(index, branch, tuple(rows.values()), len(choices),
                  verify(f), flush=True)
        print(counts)


if __name__ == '__main__':
    main()

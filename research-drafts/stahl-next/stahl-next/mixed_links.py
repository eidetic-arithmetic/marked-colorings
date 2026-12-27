"""Components with one varying point in Mixed-Links.md."""
import argparse
import tempfile
from collections import defaultdict
from functools import lru_cache
from itertools import permutations, product, combinations
from math import comb, prod
from pathlib import Path

from large_links import shapes, sites
from opposite_swaps import CASES
from positive_packing import (SHAPES, DEBT, family, bijections, mask, candidates,
                              ordinary, expand)
from square_cases import Formula, replay
from terminal_accounting import TOP, bits, sub


A = 3840
W = TOP ^ A
BASE = {5: -3086, 8: 2674, 9: 6514, 12: 12514}


def describe(data):
    groups, f, J = data
    M = {z for z, c in f.items() if not c}
    K = {B for C in J for B in sub(TOP ^ C, 4)
         if {f.get(B | t) for t in bits(TOP ^ C ^ B)} == {1, 2, 3}}
    return groups, f, J, M, K


def mixed():
    for n in (3, 4):
        for row, (s, P, key) in enumerate(shapes(n)):
            if len(set(key)) == 1:
                continue
            a, w, Z, g, f, faces = sites(n, s, P, key)
            assert (a, w) == (A, W)
            J = {A | t for t in bits(Z)}
            groups = defaultdict(int)
            for u in bits(TOP):
                def swap(x, v):
                    return x ^ u ^ v if bool(x & u) != bool(x & v) else x

                rep = next(v for v in bits(TOP) if swap(A, v) == A and swap(Z, v) == Z
                           and all(g[swap(t, v), swap(r, v)] == i
                                   for (t, r), i in g.items()))
                groups[rep] |= u
            data = describe((tuple(sorted(groups.values(), key=int.bit_count)), f, J))
            assert data[-1] == {z & W for z in faces if z & A}
            # At B shared by two members, test the direct rule at both omissions.
            direct = defaultdict(list)
            for t, profile in zip(bits(Z), P):
                blocks = [[v for v in bits(W ^ t) if g[t, v] == i] for i in range(1, 4)]
                for T in product(*blocks):
                    if sum(T) & Z:
                        B = W ^ t ^ sum(T)
                        i = f[B | t]-1
                        direct[B].append(not (prod(profile) == 8 and profile[i] == 4))
            assert all(len(pair) == 2 for pair in direct.values())
            debt = sum(BASE[prod(v)] for v in P)-240*sum(map(all, direct.values()))
            yield 'M'+str(100*n+row), data, debt


def positions(target, patterns, available):
    """Fix a target. Place the common four-set, then the other eight points."""
    groups, f, J, M, K = target
    lost = {i: {w for z, k in f.items() if k == i for w in sub(TOP ^ z, 5)}
            for i in range(1, 4)}
    for R in sub(TOP, 4):
        # In each target group, R uses an initial segment.
        if any(b & R and b & ~R and max(bits(b & R)) > min(bits(b & ~R))
               for b in groups):
            continue
        V = TOP ^ R
        choices = {t for t in bits(V) if not f.get(R | t) and (R | t) not in J}
        if len(choices) < 3:
            continue
        reuse = sum((R | t) in M for t in choices)
        cost = {}
        for B in sub(V, 4):
            if B in K or any(f.get(B | t) for t in bits(R)):
                continue
            if sum(f.get(B | t) != 0 for t in bits(V ^ B)) < 3:
                continue
            cost[B] = sum((B | t) not in M for t in bits(R))
        prices = sorted(cost.values())
        target_groups = tuple(b & V for b in groups if b & V)
        for name in available:
            b, g, L, N, H = patterns[name]
            limit = 89-len(M)-max(0, len(L)-reuse)
            if len(cost) < len(H) or sum(prices[:len(H)]) > limit:
                continue
            moving = tuple(t for t in b if t != A)
            assert sum(moving) == W
            for perm in bijections(target_groups, moving):
                if any(perm[z ^ A] not in choices for z in L):
                    continue

                def move(z):
                    return sum(perm[t] for t in bits(z))

                left = limit
                for B in H:
                    left -= cost.get(move(B), 99)
                    if left < 0:
                        break
                else:
                    perm.update(zip(bits(A), bits(R)))
                    if any(f.get(move(z)) for z in N):
                        continue
                    extra = {move(z) for z in N}-M
                    if len(M)+len(extra) > 89:
                        continue
                    labels = {move(z): i for z, i in g.items() if i}
                    if M.isdisjoint(labels) and any(
                            all(f.get(z, h[i-1]) == h[i-1] and z not in lost[h[i-1]]
                                for z, i in labels.items())
                            for h in permutations((1, 2, 3))):
                        yield name, perm, extra


def quick_test(f, extra):
    q = Formula()

    def col(z, i):
        return q.var('col', z, i)

    for z in sub(TOP, 5):
        q.add(*(col(z, i) for i in range(4)))
        for i, j in combinations(range(4), 2):
            q.add(-col(z, i), -col(z, j))
        for w in sub(TOP ^ z, 5):
            if w < z:
                for i in (1, 2, 3):
                    q.add(-col(z, i), -col(w, i))
    for z, i in f.items():
        q.add(col(z, i))
    for z in extra:
        q.add(col(z, 0))
    limit = 89-len(extra)-list(f.values()).count(0)
    q.at_most([col(z, 0) for z in sub(TOP, 5) if z not in f and z not in extra], limit)
    return q


def opposite(patterns, names, args):
    bounds = []
    for index in (1, 2, 3, 4, 5, 6, 11):
        h, j, length = CASES[index-1]
        data = describe(family(h, j, (1, 2) if length == 2 else (1,)))
        groups, f, J, M, K = data
        bound = min(sum((z & R).bit_count() not in (1, 4) for z in M)
                    for D in M-J for R in sub(D, 4))
        bounds.append(bound)
    assert bounds == [53, 57, 57, 55, 55, 52, 38]
    print('opposite', bounds, flush=True)
    with tempfile.TemporaryDirectory() as folder:
        tests = 0
        for name, perm, extra in positions(data, patterns, names):
            members = {sum(perm[t] for t in bits(z)) for z in patterns[name][2]}
            if members & M:
                q = quick_test(f, extra)
                line = replay(q, Path(folder)/'both.cnf', args.solver, args.checker)
                print('both', name, len(extra), len(q.names), len(q.clauses), line, flush=True)
                tests += 1
        assert tests == 3


def partners(patterns, roots, debt):
    out = defaultdict(set)

    def record(first, second, perm):
        if first not in roots:
            return
        M = patterns[first][3]
        L, N = patterns[second][2:4]
        if second in roots and len(N) > len(M):
            return
        members = frozenset(sum(perm[t] for t in bits(z)) for z in L)
        if second not in debt:
            assert not members & M
            return
        extra = frozenset(sum(perm[t] for t in bits(z)) for z in N)-M
        out[first].add((second, extra, members))

    for first in (*SHAPES, *roots):
        names = [k for k in roots if first <= k or first not in roots]
        for second, perm, _ in positions(patterns[first], patterns, names):
            record(first, second, perm)
            record(second, first, {v: u for u, v in perm.items()})
    return out


def tree_test(M, Y, J):
    for t in range(3, 7):
        total = 84-3*t-4*comb(6-t, 2)
        for S in sub(TOP, 4):
            if any(not z & S for z in Y):
                avoid = sum(not z & S for z in M-J)
                overlap = sum((z & S).bit_count() == 3 for z in M) + min(t, avoid)
                assert len(M)+total-overlap >= 90


def shadow_bound(K, remaining):
    shadows = [0]
    for B in K:
        new = mask(sub(B, 3))
        shadows += [v | new for v in shadows]

    @lru_cache(None)
    def costs(already):
        best = [99]*(len(K)+1)
        for i, family in enumerate(shadows):
            size = i.bit_count()
            best[size] = min(best[size], (family & ~already).bit_count())
        return best

    @lru_cache(None)
    def lower(used):
        budget = remaining-used.bit_count()
        values = [0]*(budget+1)
        for pair in sub(A, 2):
            row = costs((used >> pair) & ((1 << 256)-1))
            values = [max(i+values[j-v] for i, v in enumerate(row) if v <= j)
                      for j in range(budget+1)]
        return 4*len(K)-2*values[budget]

    return lower


def verify(first, data, debt, reps):
    groups, f, J, M, K = data
    Y = {z for z in M if (z & A).bit_count() == 1}
    assert len(Y) == 4*len(K)
    tree_test(M, Y, J)
    occupied = mask(M)
    remaining = 89-len(M)
    rows = candidates(f, M, Y)
    alone = ordinary(Y, rows, remaining, set())
    if first in ('M307', 'M308', 'M310'):
        assert M == J | Y
        lower = shadow_bound(K, remaining)
        alone = max(alone, lower(0))
    assert 734*alone >= debt[first]
    pool = expand(groups, reps) if reps else []

    def cost(name, active):
        return debt[name]+734*(active & occupied).bit_count()

    def worst(used, active, choices, fcount, bill, credit):
        value = (credit if credit is not None else 734*lower(used))-bill
        while choices:
            k, further, members = choices.pop()
            if (members & active or (used | further).bit_count() > remaining
                    or (k == 'F' and fcount == 3)):
                continue
            value = min(value, worst(used | further, active | members, choices.copy(),
                                     fcount+(k == 'F'), bill+cost(k, members), credit))
        return value

    margins = []
    refined = 0
    for name, extra, members in reps:
        used = mask(extra)
        active = mask(members)
        choices = [(k, s, a) for k, s, a in pool if not a & active
                   and s.bit_count() <= len(extra) and (s | used).bit_count() <= remaining]
        bill = debt[first]+cost(name, active)
        credit = 734*ordinary(Y, rows, remaining, extra)
        margin = worst(used, active, choices.copy(), int(name == 'F'), bill, credit)
        if margin < 0:
            assert first == 'M310'
            refined += 1
            margin = worst(used, active, choices, int(name == 'F'), bill, None)
        assert margin >= 0
        margins.append(margin)
    print(first, len(M), debt[first], alone, len(reps), len(pool),
          refined, min(margins, default='-'), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    patterns = {k: describe(v) for k, v in SHAPES.items()}
    names = []
    roots = []
    debt = DEBT.copy()
    for name, data, price in mixed():
        names.append(name)
        patterns[name] = data
        if price <= -782*len(data[2]):
            print('retained', name, price, flush=True)
        else:
            roots.append(name)
            debt[name] = max(price, 0)
    print('mixed', len(names), 'roots', len(roots), flush=True)
    opposite(patterns, names, args)
    joint = partners(patterns, roots, debt)
    for name in sorted(roots, key=lambda k: -len(patterns[k][3])):
        verify(name, patterns[name], debt, joint[name])


if __name__ == '__main__':
    main()

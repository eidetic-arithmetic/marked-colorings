"""Separated color at a mixed component. See Separated-Factor.md."""
import argparse
import tempfile
from collections import defaultdict
from itertools import product, combinations, combinations_with_replacement, permutations
from math import comb
from pathlib import Path

from large_links import graphs, minimum
from square_cases import Formula, replay
from terminal_accounting import TOP, bits, options, sub
from triple_exterior_cases import lex


def local(s, n, a, key):
    W = (1 << (8-s))-1
    Z = (1 << n)-1
    c = {}
    for (u, v), i in zip(combinations(bits(Z), 2), key):
        c[u, v] = c[v, u] = i
    for t in bits(Z):
        for j, v in enumerate(bits(W ^ Z)):
            c[t, v] = int(j >= a)
    labels = [set(), set()]
    opposite = set()
    for t in bits(Z):
        groups = [[v for v in bits(W ^ t) if c[t, v] == i] for i in (0, 1)]
        for x, y in product(*groups):
            L = W ^ t ^ x ^ y
            opposite.add(L)
            labels[0].add(L | x)
            labels[1].add(L | y)
    return W, Z, c, opposite, labels


def intersecting(row):
    return all(x & y for x in row for y in row)


def patterns(s, n, isolated):
    """Two internal colors, with a third external class of size s."""
    for a in range((9-s-n)//2, 9-s-n):
        b = 8-s-n-a
        for degrees in combinations_with_replacement(range(n), n):
            if sum(degrees) % 2 or max(degrees) == 0 or min(degrees) == n-1:
                continue
            P = tuple((a+i, b+n-1-i, s) for i in degrees)
            if any(min(v) == 0 for v in P):
                continue
            d = (sum(x*y for x, y, _ in P)+n*a*b)//2
            allowed = []
            for r, f, h, g in isolated:
                size = 4-r
                count = {(s, 5-s, 0): g*d, (s-1, 6-s, 0): h*a*b,
                         (s-1, 5-s, 1): r*h*d}
                k = (size, 1, r)
                count[k] = max(count.get(k, 0), n*f)
                if sum(count.values()) <= 89:
                    allowed.append((size, f))
            if not allowed:
                continue
            for key in graphs(n, (a, b, s), P):
                # The distinguished color must remain fixed under renaming.
                if not minimum(n, (a, b, -1), P, key):
                    continue
                W, Z, c, L, F = local(s, n, a, key)
                assert len(L) == d
                if s in (2, 3) and not all(map(intersecting, F)):
                    continue
                available = [(size, f) for size, f in allowed
                             if intersecting(L) or size < s or f <= comb(s+size-1, s-1)]
                if available:
                    yield (n, a, key), available


def match(row):
    used = {}

    def augment(x, seen):
        for y in row:
            if x & y or y in seen:
                continue
            seen.add(y)
            if y not in used or augment(used[y], seen):
                used[y] = x
                return True
        return False

    return sum(augment(x, set()) for x in row)


def pair_graph(n, a, key, available):
    W, Z, c, L, F = local(2, n, a, key)
    forced = [z for z in sub(W, 2) if any(not z & w for w in F[1])
              and any(not z & w for w in L)]
    assert match(forced) >= 10
    T = TOP ^ W
    pairs = sub(T, 2)
    triples = [z for z in sub(T, 3) if z < (T ^ z)]
    split = [(sum(1 << i for i, e in enumerate(pairs) if not e & ~z),
              sum(1 << i for i, e in enumerate(pairs) if not e & z)) for z in triples]
    remaining = set()
    for mask in range(1, 1 << len(pairs)):
        f = mask.bit_count()
        if f < 2:
            continue
        support = 0
        for i, e in enumerate(pairs):
            if mask >> i & 1:
                support |= e
        v = support.bit_count()
        if (v-2, f) not in available:
            continue
        cuts = sum(bool(x & mask and y & mask) for x, y in split)
        if n*f + len(L)*(15-f-comb(6-v, 2)) + 10*cuts >= 90:
            continue
        edges = [e for i, e in enumerate(pairs) if mask >> i & 1]
        assert n == 3 and intersecting(edges)
        remaining.add((v, f))
    print('pair', n, a, key, 'forced', len(forced), 'surviving', sorted(remaining),
          flush=True)
    return remaining


def parameters():
    for s in range(2, 6):
        isolated = [(4-b, f, h, g) for b in range(1, 5) for f, h, g in options(s, b)]
        shapes = {key: vals for n in range(3, 9-s)
                  for key, vals in patterns(s, n, isolated)}
        if s == 2:
            assert set(shapes) == {(3, 3, (1, 1, 0)), (4, 2, (1, 1, 1, 0, 0, 0)),
                                   (5, 1, (1, 1, 1, 1, 0, 0, 0, 0, 0, 0))}
            survivors = set()
            for params, available in shapes.items():
                survivors.update(pair_graph(*params, available))
            assert survivors == {(3, 2), (3, 3), (4, 3), (5, 4), (6, 5)}
        elif s == 4:
            assert set(shapes) == {(3, 1, (1, 1, 0)), (4, 0, (1, 0, 1, 1, 0, 0))}
            for params, available in shapes.items():
                W, Z, c, L, F = local(s, *params)
                assert not all(map(intersecting, F))
                print('four', params, 'counts', len(available), flush=True)
                for b, f in available:
                    assert (b == 1 and f == 2
                            and Z.bit_count() == 3) or b >= 3
        else:
            assert not shapes


def geometry(s, kind):
    W, Z, c, L, F = local(s, 3, 5-s, (1, 1, 0))
    T = TOP ^ W
    p = bits(T)
    if s == 2:
        H = ({x | y for x, y in combinations(p[:3], 2)} if kind == 0
             else {p[0] | u for u in p[1:kind+1]})
    else:
        H = {sum(p[:3])+u for u in p[3:5]}
    fixed = {}
    members = set()
    faces = defaultdict(lambda: defaultdict(set))

    def put(z, k):
        assert fixed.get(z, k) == k
        fixed[z] = k

    for h, t in product(H, bits(Z)):
        D = (T ^ h) | t
        members.add(D)
        put(D, 0)
        groups = [[w for w in bits(W ^ t) if c[t, w] == i] for i in (0, 1)]
        for x, y, u in product(*groups, bits(h)):
            B = TOP ^ D ^ x ^ y ^ u
            for i, v in enumerate((x, y, u), 1):
                put(B | v, i)
            for v in bits(D ^ t):
                if h ^ u ^ v in H:
                    put(B | v, 3)
                else:
                    put(B | v, 0)
                    for i, w in enumerate((x, y, u), 1):
                        faces[B | v][i].add(w)
    assert {z for z, k in fixed.items() if k == 0} == members | set(faces)
    return fixed, faces, members


def base(fixed, faces, members):
    """Coloring, activity and symmetry, before counting the remaining misses."""
    f = Formula()

    def col(z, i):
        return f.var('col', z, i)

    def act(z):
        return f.var('act', z)

    for z in sub(TOP, 5):
        f.add(*(col(z, i) for i in range(4)))
        for i, j in combinations(range(4), 2):
            f.add(-col(z, i), -col(z, j))
        for w in sub(TOP ^ z, 5):
            if w < z:
                for i in range(1, 4):
                    f.add(-col(z, i), -col(w, i))
    for z, k in fixed.items():
        f.add(col(z, k))
    for D, labels in faces.items():
        d = act(D)
        V = TOP ^ D

        def a(x, i):
            return f.var('a', D, x, i)

        for i, points in labels.items():
            for x in points:
                f.add(-d, a(x, i))
        for x in bits(V):
            f.add(-d, *(a(x, i) for i in (1, 2, 3)))
            for i, j in combinations(range(1, 4), 2):
                f.add(-a(x, i), -a(x, j))
        for x, y in combinations(bits(V), 2):
            for i in (1, 2, 3):
                f.add(-d, -a(x, i), -col(V ^ x ^ y, i))
                f.add(-d, -a(y, i), -col(V ^ x ^ y, i))
                f.add(-d, -a(x, i), a(y, i), -col(V ^ x ^ y, 0))
        for x, y, z in combinations(bits(V), 3):
            for i, j, k in permutations(range(1, 4)):
                f.add(d, -col(V ^ x ^ y, i), -col(V ^ x ^ z, j), -col(V ^ y ^ z, k))
        for x, y, z in product(labels[1], labels[2], labels[3]):
            f.add(d, col(V ^ x ^ y, 0), col(V ^ x ^ z, 0), col(V ^ y ^ z, 0))

    extras = {z for z in sub(TOP, 5) if z not in fixed and
              any((z ^ e).bit_count() == 2 for e in members)}
    word = [act(z) for z in sorted(faces)]+[col(z, 0) for z in sorted(extras)]
    for a, b in combinations(bits(TOP), 2):
        def swap(z):
            return z ^ a ^ b if bool(z & a) != bool(z & b) else z
        if ({swap(z): k for z, k in fixed.items()} == fixed and
                {swap(z) for z in members} == members):
            row = [act(swap(z)) for z in sorted(faces)]
            row += [col(swap(z), 0) for z in sorted(extras)]
            lex(f, [(i, j) for i, j in zip(word, row) if i != j])
    order = [z for z in sub(TOP, 5) if z not in fixed]
    order.sort(key=lambda z: (z not in extras, z))
    return f, order


def formula(s, kind):
    fixed, faces, members = geometry(s, kind)
    f, order = base(fixed, faces, members)
    f.at_most([f.var('col', z, 0) for z in order], 89-list(fixed.values()).count(0))
    return f, len(members)+len(faces)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    parameters()
    with tempfile.TemporaryDirectory() as folder:
        for s, kind in [(4, 0), (2, 4), (2, 5), (2, 3), (2, 0), (2, 2)]:
            f, m = formula(s, kind)
            print(s, kind, m, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'factor.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

"""One varying point at active misses, for Large-Links.md."""
import argparse
import tempfile
from collections import defaultdict
from itertools import combinations, permutations, product
from math import prod
from pathlib import Path

from square_cases import Formula, replay
from terminal_accounting import TOP, bits, sub
from triple_exterior_cases import lex


TYPES = ((5, 1, 1), (4, 2, 1), (3, 3, 1), (3, 2, 2))
PROFILES = sorted(set(p for row in TYPES for p in permutations(row)))
COLORS = (0, 1, 2)


def profiles(n, s):
    """Sorted profiles at the n vertices. Use (6) of Effective-Links.md."""
    choices = [v for v in PROFILES if all(x >= y for x, y in zip(v, s))]
    p = prod(s)

    def visit(start, used, left):
        if len(used) == n:
            if (sum(map(prod, used))-n*p) % 2 == 0:
                yield used
            return
        for i in range(start, len(choices)):
            v = choices[i]
            if prod(v)+5*(n-len(used)-1) <= left:
                yield from visit(i, used+(v,), left-prod(v))

    yield from visit(0, (), (89-n-(2*n+1)*p)//2)


def graphs(n, s, P):
    """One edge color per pair. Demand connectedness by effective edges."""
    g = [[None]*n for _ in range(n)]
    quota = [[x-y for x, y in zip(v, s)] for v in P]
    edges = list(combinations(range(n), 2))

    def visit(pos):
        if pos == len(edges):
            seen = {0}
            old = 0
            while old < len(seen):
                old = len(seen)
                for u, v in edges:
                    if (u in seen) == (v in seen):
                        continue
                    if all(s[i] or any(g[t][u] == g[t][v] == i for t in range(n))
                           for i in COLORS if i != g[u][v]):
                        seen.update((u, v))
            if len(seen) == n:
                yield tuple(g[u][v] for u, v in edges)
            return
        u, v = edges[pos]
        for i in COLORS:
            if not quota[u][i] or not quota[v][i]:
                continue
            if any(len({g[t][u], g[t][v], i}) == 3 for t in range(u)):
                continue
            quota[u][i] -= 1
            quota[v][i] -= 1
            g[u][v] = g[v][u] = i
            yield from visit(pos+1)
            quota[u][i] += 1
            quota[v][i] += 1

    yield from visit(0)


def minimum(n, s, P, key):
    """Compare color renamings, then vertex orders preserving the sorted profiles."""
    edges = list(combinations(range(n), 2))
    g = dict(zip(edges, key))
    for perm in permutations(COLORS):
        if tuple(s[i] for i in perm) != s:
            continue
        F = [tuple(v[i] for i in perm) for v in P]
        if tuple(sorted(F)) != P:
            if tuple(sorted(F)) < P:
                return False
            continue
        blocks = [[i for i in range(n) if F[i] == v] for v in sorted(set(P))]
        for order in product(*map(permutations, blocks)):
            u = sum(order, ())
            if tuple(perm.index(g[tuple(sorted((u[i], u[j])))]) for i, j in edges) < key:
                return False
    return True


def shapes(n):
    for a in range(9-n):
        for b in range(a+1):
            c = 8-n-a-b
            if not 0 <= c <= b:
                continue
            s = (a, b, c)
            for P in profiles(n, s):
                for key in graphs(n, s, P):
                    if minimum(n, s, P, key):
                        yield s, P, key


def sites(n, s, P, key):
    """Reconstruct the required opposite faces, colors and misses."""
    W = 255
    A = TOP ^ W
    Z = (1 << n)-1
    g = {}
    for (u, v), i in zip(combinations(bits(Z), 2), key):
        g[u, v] = g[v, u] = i+1
    external = [i+1 for i in COLORS for _ in range(s[i])]
    for t in bits(Z):
        for u, i in zip(bits(W ^ Z), external):
            g[t, u] = i
    fixed = {}
    faces = defaultdict(lambda: defaultdict(set))

    def force(z, i):
        assert fixed.get(z, i) == i
        fixed[z] = i

    for t, profile in zip(bits(Z), P):
        force(A | t, 0)
        blocks = [[u for u in bits(W ^ t) if g[t, u] == i] for i in range(1, 4)]
        assert tuple(map(len, blocks)) == profile
        for T in product(*blocks):
            B = W ^ t ^ sum(T)
            for i, u in enumerate(T, 1):
                force(B | u, i)
            for x in bits(A | (0 if sum(T) & Z else t)):
                force(B | x, 0)
                for i, u in enumerate(T, 1):
                    faces[B | x][i].add(u)
    assert list(fixed.values()).count(0) == n + 2*sum(map(prod, P)) + (2*n+1)*prod(s)
    return A, W, Z, g, fixed, faces


def formula(n, s, P, key):
    A, W, Z, g, fixed, faces = sites(n, s, P, key)
    f = Formula()

    def col(z, i):
        return f.var('col', z, i)

    def act(z):
        return f.var('act', z)

    for z in sub(TOP, 5):
        f.add(*(col(z, i) for i in range(4)))
        for a, b in combinations(range(4), 2):
            f.add(-col(z, a), -col(z, b))
        for w in sub(TOP ^ z, 5):
            if w < z:
                for i in range(1, 4):
                    f.add(-col(z, i), -col(w, i))
    for z, i in fixed.items():
        f.add(col(z, i))
    for D, labels in faces.items():
        V = TOP ^ D
        d = act(D)

        def a(x, i):
            return f.var('label', D, x, i)

        for i, points in labels.items():
            for x in points:
                f.add(-d, a(x, i))
        for x in bits(V):
            f.add(-d, *(a(x, i) for i in range(1, 4)))
            for i, j in combinations(range(1, 4), 2):
                f.add(-a(x, i), -a(x, j))
        for x, y in combinations(bits(V), 2):
            for i in range(1, 4):
                f.add(-d, -a(x, i), -col(V ^ x ^ y, i))
                f.add(-d, -a(y, i), -col(V ^ x ^ y, i))
                f.add(-d, -a(x, i), a(y, i), -col(V ^ x ^ y, 0))
        for x, y, z in combinations(bits(V), 3):
            for i, j, k in permutations(range(1, 4)):
                f.add(d, -col(V ^ x ^ y, i), -col(V ^ x ^ z, j), -col(V ^ y ^ z, k))
        for x, y, z in product(labels[1], labels[2], labels[3]):
            f.add(d, col(V ^ x ^ y, 0), col(V ^ x ^ z, 0), col(V ^ y ^ z, 0))

    extras = set()
    no_rainbow = set()
    for t, profile in zip(bits(Z), P):
        for y, v in product(bits(A), bits(W ^ t)):
            z = A ^ y ^ t ^ v
            extras.add(z)
            if profile[g[t, v]-1] <= 2:
                no_rainbow.add(z)
    for E in sorted(no_rainbow):
        V = TOP ^ E
        for x, y, z in combinations(bits(V), 3):
            for i, j, k in permutations(range(1, 4)):
                f.add(-col(V ^ x ^ y, i), -col(V ^ x ^ z, j), -col(V ^ y ^ z, k))

    word = [act(D) for D in sorted(faces)] + [col(E, 0) for E in sorted(extras)]
    for a, b in combinations(bits(TOP), 2):
        def swap(z):
            return z ^ a ^ b if bool(z & a) != bool(z & b) else z
        if swap(A) == A and swap(Z) == Z and all(
                g[swap(t), swap(u)] == i for (t, u), i in g.items()):
            row = [act(swap(D)) for D in sorted(faces)]
            row += [col(swap(E), 0) for E in sorted(extras)]
            lex(f, [(i, j) for i, j in zip(word, row) if i != j])
    order = [z for z in sub(TOP, 5) if z not in fixed]
    order.sort(key=lambda z: (z not in extras, -(z & A).bit_count(), z))
    f.at_most([col(z, 0) for z in order], 89-list(fixed.values()).count(0))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for n in range(8, 4, -1):
            count = rows = total = 0
            for s, P, key in shapes(n):
                count += 1
                mass = n + 2*sum(map(prod, P)) + (2*n+1)*prod(s)
                if mass < 69:
                    assert (all(prod(v) == 5 for v in P) or
                            (n == 5 and sorted(map(prod, P)) == [5, 5, 5, 5, 8]))
                    print(n, count, mass, 'retained', s, P, key, flush=True)
                    continue
                f = formula(n, s, P, key)
                line = replay(f, Path(folder)/'links.cnf', args.solver, args.checker)
                rows += 1
                total += int(line.split()[1])
                print(n, count, mass, len(f.names), len(f.clauses), line, flush=True)
            print('summary', n, count, rows, total, flush=True)


if __name__ == '__main__':
    main()

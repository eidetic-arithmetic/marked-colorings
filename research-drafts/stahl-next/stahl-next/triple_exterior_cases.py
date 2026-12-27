"""Residual shapes for type 331. See Triple-Exterior-Cases.md."""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path
import tempfile

from square_cases import Formula, replay
from terminal_accounting import TOP, bits, sub


CASES = [(1, (21, 26, 28)), (1, (25, 26, 28)),
         (2, (21, 26, 28)), (2, (25, 26, 28)),
         (2, (13, 22, 26, 28)), (2, (22, 25, 26, 28)),
         (2, (49, 50, 52, 56)), (1, (11, 13, 14)), (1, (7, 11, 13, 14)),
         (2, (11, 13, 14)), (1, (13, 14)), (2, (13, 14))]


def forced_sites(H, P, U, Z):
    out = {}
    for h in H:
        for u in bits(U):
            out[TOP ^ h ^ P ^ u] = 0
        for p in bits(P):
            out[h ^ P ^ p] = 1
    for d in {pair for h in H for pair in sub(h, 2)}:
        out[d ^ P] = 2
        for p in bits(P):
            for u in bits(U):
                out[d ^ P ^ p ^ u] = 3
            for z in bits(Z ^ d):
                if (d ^ z) not in H:
                    out[d ^ P ^ p ^ z] = 0
    return out


def lex(f, pairs):
    equal = None
    for i, j in pairs:
        prefix = [] if equal is None else [-equal]
        f.add(*prefix, -i, j)
        nxt = f.var('pre', len(f.names))
        f.add(*prefix, -i, -j, nxt)
        f.add(*prefix, i, j, nxt)
        equal = nxt


def shape_formula(L, triples):
    P = 7
    U = ((1 << L)-1) << 3
    Z = TOP ^ P ^ U
    H = {h << (3+L) for h in triples}
    fixed = forced_sites(H, P, U, Z)
    f = Formula()

    def col(z, k):
        return f.var('col', z, k)

    def act(z):
        return f.var('active', z)

    for z in sub(TOP, 5):
        f.add(*(col(z, k) for k in range(4)))
        for a, b in combinations(range(4), 2):
            f.add(-col(z, a), -col(z, b))
        for w in sub(TOP ^ z, 5):
            if w < z:
                for k in range(1, 4):
                    f.add(-col(z, k), -col(w, k))
    for z, k in fixed.items():
        f.add(col(z, k))

    opposite = [D for D, k in fixed.items() if not k and (D & P).bit_count() == 2]
    for D in opposite:
        T = D & Z
        p = P ^ (D & P)
        V = TOP ^ D
        d = act(D)
        W = sum(w for w in bits(Z ^ T) if any((T ^ t ^ w) in H for t in bits(T)))

        def c(x, i):
            return f.var('a', D, x, i)

        for i, group in enumerate((W, p, U), 1):
            for x in bits(group):
                f.add(-d, c(x, i))
        for x in bits(V):
            f.add(-d, *(c(x, i) for i in range(1, 4)))
            for i, j in combinations(range(1, 4), 2):
                f.add(-c(x, i), -c(x, j))
        for x, y in combinations(bits(V), 2):
            z = V ^ x ^ y
            for i in range(1, 4):
                f.add(-d, -c(x, i), -col(z, i))
                f.add(-d, -c(y, i), -col(z, i))
                f.add(-d, -c(x, i), c(y, i), -col(z, 0))
        for x, y, z in product(bits(W), bits(p), bits(U)):
            f.add(d, col(V ^ x ^ y, 0), col(V ^ x ^ z, 0), col(V ^ y ^ z, 0))
        for x, y, z in combinations(bits(V), 3):
            for i, j, k in permutations(range(1, 4)):
                f.add(d, -col(V ^ x ^ y, i), -col(V ^ x ^ z, j), -col(V ^ y ^ z, k))

    extras = set()
    for h, u in product(H, bits(U)):
        C = TOP ^ h ^ P ^ u
        for x, t in product(bits(C), bits(TOP ^ C)):
            E = C ^ x ^ t
            if E in fixed:
                continue
            extras.add(E)
            if t == u:
                v = TOP ^ E
                for a, b, c in combinations(bits(v), 3):
                    for i, j, k in permutations(range(1, 4)):
                        f.add(-col(v ^ a ^ b, i), -col(v ^ a ^ c, j), -col(v ^ b ^ c, k))

    if max(triples) < 16:
        support, common = 0, TOP
        for h in H:
            support |= h
            common &= h
        word = [(z, True) for z in opposite] + [(z, False) for z in sorted(extras)]

        def lit(z, flag):
            return act(z) if flag else col(z, 0)

        for group in (U, P, support ^ common, common, Z ^ support):
            for a, b in combinations(bits(group), 2):
                def swap(z):
                    return z ^ a ^ b if bool(z & a) != bool(z & b) else z
                assert {swap(h) for h in H} == H
                lex(f, [(lit(z, flag), lit(swap(z), flag)) for z, flag in word if swap(z) != z])

    order = [z for z in sub(TOP, 5) if z not in fixed]
    order.sort(key=lambda z: ((z & P).bit_count(), z & P, z))
    f.at_most([col(z, 0) for z in order], 89-list(fixed.values()).count(0))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=1)
    parser.add_argument('--stop', type=int, default=10)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for i in range(args.start, args.stop+1):
            L, H = CASES[i-1]
            f = shape_formula(L, H)
            print(i, L, H, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'shape.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

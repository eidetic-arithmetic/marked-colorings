"""Preserving swaps at forced opposite sites. See Opposite-Swaps.md."""
import argparse
from itertools import combinations, permutations, product
from collections import defaultdict
from pathlib import Path
import tempfile

from square_cases import Formula, replay
from terminal_accounting import TOP, bits, sub
from triple_exterior_cases import lex


CASES = [((15, 23, 27), (3,), 1), ((15, 23, 27, 29), (3,), 1),
         ((15, 23, 27, 29, 30), (3,), 1), ((15, 23, 39), (3,), 1),
         ((15, 23, 43), (3,), 1), ((15, 23), (3, 5), 1),
         ((15, 23), (3,), 1), ((15,), (3, 5), 1), ((15,), (3, 6, 12), 1),
         ((13, 14), (7,), 1), ((13, 14), (7,), 2)]


def formula(H, J, length, *, effective_only=False):
    f = Formula()
    U = (1 << length)-1
    first = {h << length for h in H}
    offset = max(first).bit_length()
    second = {j << offset for j in J}
    blocks = first, second, set(bits(U))
    targets = U
    if J[0].bit_count() == 2:
        for j in second:
            targets |= j

    def col(z, i):
        return f.var('col', z, i)

    def act(z):
        return f.var('act', z)

    fixed = {}
    faces = defaultdict(lambda: defaultdict(set))
    sources = []

    def force(z, k):
        assert fixed.get(z, k) == k
        fixed[z] = k

    for h, j, u in product(*blocks):
        V = h | j | u
        C = TOP ^ V
        sources.append(C)
        force(C, 0)
        for T in product(bits(h), bits(j), bits(u)):
            B = V ^ sum(T)
            for i, z in enumerate(T, 1):
                force(B | z, i)
            for x in bits(C):
                k = next((a+1 for a in range(3)
                          if ((h, j, u)[a] ^ T[a] ^ x) in blocks[a]), 0)
                force(B | x, k)
                if not k:
                    for i, y in enumerate(T, 1):
                        faces[B | x][i].add(y)

    for z in sub(TOP, 5):
        f.add(*(col(z, i) for i in range(4)))
        for i, k in combinations(range(4), 2):
            f.add(-col(z, i), -col(z, k))
        for w in sub(TOP ^ z, 5):
            if w < z:
                for i in (1, 2, 3):
                    f.add(-col(z, i), -col(w, i))
    for z, k in fixed.items():
        f.add(col(z, k))

    for D, labels in faces.items():
        d = act(D)
        V = TOP ^ D

        def a(x, i):
            return f.var('lab', D, x, i)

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
        pin = {x: i for i, points in labels.items() for x in points}
        for x, y, z in product(labels[1], labels[2], labels[3]):
            if len({x, y, z}) == 3:
                f.add(d, col(V ^ x ^ y, 0), col(V ^ x ^ z, 0), col(V ^ y ^ z, 0))

        # In the weaker test use only the implication to a missed neighbor.
        for T in combinations(bits(V), 3):
            B = V ^ sum(T)
            for perm in permutations(range(1, 4)):
                if any(pin.get(t, i) != i for t, i in zip(T, perm)):
                    continue
                guard = [-d]+[-a(t, i) for t, i in zip(T, perm) if t not in pin]
                for y in bits(D):
                    for t, i in zip(T, perm):
                        sw = f.var('sw', D, y, t)
                        if not effective_only:
                            f.add(*guard, -sw, col(B ^ y, i))
                        f.add(*guard, sw, -col(B ^ y, i))
                        f.add(-sw, col(D ^ y ^ t, 0))

    extras = set()
    for C in sources:
        for x, t in product(bits(C), bits(TOP ^ C)):
            E = C ^ x ^ t
            if E in fixed:
                continue
            extras.add(E)
            if t & targets:
                V = TOP ^ E
                for x, y, z in combinations(bits(V), 3):
                    for i, j, k in permutations(range(1, 4)):
                        f.add(-col(V ^ x ^ y, i), -col(V ^ x ^ z, j), -col(V ^ y ^ z, k))

    word = [(z, True) for z in sorted(faces)] + [(z, False) for z in sorted(extras)]

    def lit(z, flag):
        return act(z) if flag else col(z, 0)

    for a, b in combinations(bits(TOP), 2):
        def swap(z):
            return z ^ a ^ b if bool(z & a) != bool(z & b) else z
        if all({swap(h) for h in block} == block for block in blocks):
            lex(f, [(lit(z, flag), lit(swap(z), flag))
                    for z, flag in word if swap(z) != z])
    order = [z for z in sub(TOP, 5) if z not in fixed]
    order.sort(key=lambda z: (z not in extras, z % 2, z))
    f.at_most([col(z, 0) for z in order], 89-list(fixed.values()).count(0))
    return f


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=1)
    parser.add_argument('--stop', type=int, default=6)
    parser.add_argument('--effective-only', action='store_true')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as folder:
        for i in range(args.start, args.stop+1):
            f = formula(*CASES[i-1], effective_only=args.effective_only)
            print(i, len(f.names), len(f.clauses),
                  replay(f, Path(folder)/'opposite.cnf', args.solver, args.checker),
                  flush=True)


if __name__ == '__main__':
    main()

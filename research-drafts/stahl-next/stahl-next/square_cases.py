"""Generate and replay square support lower bounds. See Matching-Squares.md."""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
import argparse
import subprocess
import tempfile


def patterns(n, limit):
    """Nonempty orbits of folded (n-1)-cube sets obeying (2)."""
    last = (1 << (n-1)) - 1

    def fold(v):
        return min(v, v ^ last)

    maps = [[fold(sum((x >> j & 1) << t for j, t in enumerate(p)))
             for x in range(last+1)] for p in permutations(range(n-1))]
    seen = set()
    for k in range(1, min(limit//2, (last+1)//2)+1):
        for tail in combinations(range(1, (last+1)//2), k-1):
            s = (0,) + tail
            if s in seen:
                continue
            bd = sum(fold(x ^ (1 << j)) not in s for x in s for j in range(n-1))
            if 2*k + bd > limit:
                continue
            seen.update(tuple(sorted(p[x ^ z] for x in s)) for p in maps for z in s)
            yield s


def cases(n, limit):
    yield (), ()
    for shape in patterns(n, limit):
        if shape not in ((0,), (0, 1)):
            yield shape, ()
            continue
        for witnesses in combinations_with_replacement(range(4), n-len(shape)):
            if witnesses.count(0) >= max(map(witnesses.count, witnesses)):
                yield shape, witnesses


class Formula:
    def __init__(self):
        self.names = {}
        self.clauses = []

    def var(self, *label):
        return self.names.setdefault(label, len(self.names)+1)

    def add(self, *lits):
        self.clauses.append(lits)

    def parity(self, target, *lits):
        for signs in product((1, -1), repeat=len(lits)):
            if signs.count(-1) % 2 != target:
                self.add(*(s*x for s, x in zip(signs, lits)))

    def counts(self, lits, k):
        """If >=j inputs true, force output j (1 through k)."""
        if not lits or not k:
            return []
        if len(lits) == 1:
            return list(lits)
        b = len(lits)//2
        left = self.counts(lits[:b], k)
        right = self.counts(lits[b:], k)
        out = [self.var('aux', len(self.names)) for _ in range(min(k, len(lits)))]
        for i, a in enumerate(left):
            self.add(-a, out[i])
        for j, b in enumerate(right):
            self.add(-b, out[j])
            for i, a in enumerate(left):
                if i+j+1 < k:
                    self.add(-a, -b, out[i+j+1])
        return out

    def at_most(self, lits, k):
        if len(lits) > k:
            self.add(-self.counts(lits, k+1)[k])

    def dimacs(self, path):
        with open(path, 'w') as out:
            print('p cnf', len(self.names), len(self.clauses), file=out)
            for clause in self.clauses:
                print(*clause, 0, file=out)


def formula(n, limit, shape, witnesses, *, vertical_marks=None):
    f = Formula()
    top = (1 << n)-1
    axes = range(n)
    edges = [(x, i) for i in axes for x in range(top+1) if not (x >> i & 1)]

    def mark(x, i):
        return f.var('mark', x & ~(1 << i), i)

    def bit(x, i):
        return f.var('f', x & ~(1 << i), i)

    def pair(x, i):
        return f.var('r', min(x & ~(1 << i), (top ^ x) & ~(1 << i)), i)

    def square(x, i, j):
        return f.var('a', x & ~((1 << i) | (1 << j)), i, j)

    for x, i in edges:
        f.add(-pair(x, i), mark(x, i))
        if x < (top ^ x ^ (1 << i)):
            f.parity(int(i == 1), bit(x, i), bit(top ^ x, i), pair(x, i))
        for j in axes:
            if i == j or (x >> j & 1):
                continue
            a = square(x, i, j)
            y = x ^ (1 << j)
            z = top ^ x
            w = z ^ (1 << i)
            f.add(-a, mark(x, i), mark(y, i))
            f.add(-a, mark(z, j), mark(w, j))
            f.parity(0, a, bit(x, i), bit(y, i), bit(z, j), bit(w, j))

    if vertical_marks is None:
        # The largest pair set is in direction zero. Fix f_0 using a gradient.
        for y in range(1 << (n-2)):
            f.add(pair(2*y, 0) if y in shape else -pair(2*y, 0))
            f.add(-bit(2*y, 0))
        for i in range(1, n):
            f.at_most(sorted({pair(x, i) for x in range(top+1)}), len(shape))
    else:
        # Instead fix a known vertical list with no flags.
        for x in range(0, top+1, 2):
            f.add(mark(x, 0) if x in vertical_marks else -mark(x, 0))
            f.add(-pair(x, 0))
            f.add(-bit(x, 0))
    # A spanning tree on x_0=x_{n-1}=0.
    for x in range(2, 1 << (n-1), 2):
        f.add(-bit(x, (x & -x).bit_length()-1))
    if vertical_marks is None:
        if not shape:
            f.add(mark(0, 0))
            f.add(square(0, 0, 1))
        for j, t in enumerate(witnesses, len(shape)):
            f.add(mark((0, 1, top-1, top)[t], j))

    # Consequences of the pair boundary and the ordered row identity.
    for x, i in edges:
        for j in axes:
            if i == j:
                continue
            y = x ^ (1 << j)
            f.add(-pair(x, i), pair(y, i), mark(x, j), mark(x ^ (1 << i), j),
                  mark(x ^ top, j), mark(x ^ top ^ (1 << i), j))
            if i < j and not (x >> j & 1):
                f.parity(0, square(x, i, j), square(x, j, i), pair(x, i), pair(y, i),
                         pair(x, j), pair(x ^ (1 << i), j))

    for p in permutations(range(1, n)):
        if p[0] > p[-1]:
            continue
        order = (0,) + p
        for x in range(top+1):
            row = [pair(x, i) for i in axes]
            for t, j in enumerate(order):
                y = x
                for i in reversed(order[:t]):
                    row.append(square(y, j, i))
                    y ^= 1 << i
            f.add(*row)

    if n == 6 and vertical_marks is None and shape == (0,):
        # First minimize the number of marks, then the number of pair flags.
        for x, i in edges:
            gaps = []
            useful = [pair(x, i)]
            for j in axes:
                if j == i:
                    continue
                gap = f.var('gap', x, i, j)
                gaps.append(gap)
                f.add(-gap, -mark(x, j))
                f.add(-gap, -mark(x ^ (1 << i), j))
                useful.append(square(x, i, j))
            f.add(-pair(x, i), *gaps)
            f.add(-mark(x, i), *useful)
        # Two-Slabs excludes zero or one mark, and exactly two at
        # distance one, four or five, in any direction.
        for i in axes:
            xs = [x for x, j in edges if j == i]
            f.add(*(mark(x, i) for x in xs))
            for x in xs:
                f.add(-mark(x, i), *(mark(z, i) for z in xs if z != x))
                for y in xs:
                    if y > x and (x ^ y).bit_count() in (1, 4, 5):
                        f.add(-mark(x, i), -mark(y, i),
                              *(mark(z, i) for z in xs if z not in (x, y)))

    f.at_most([mark(x, i) for x, i in edges], limit)
    return f


def replay(f, filename, solver, checker):
    f.dimacs(filename)
    # Stream the proof. Neither the solver exit code nor its output text
    # can replace the independent derivation of the empty clause.
    with subprocess.Popen([solver, '-q', '--no-binary', '--lrat', filename, '-'],
                          stdout=subprocess.PIPE) as proc:
        try:
            checked = subprocess.run([checker, filename, '/dev/stdin'], stdin=proc.stdout,
                                     stdout=subprocess.PIPE, text=True, check=True)
            proc.stdout.read()
        except Exception:
            proc.terminate()
            raise
        if proc.wait() != 20:
            raise RuntimeError('Solver failed or found a witness')
        return checked.stdout.strip()


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('dimension', type=int, choices=(5, 6))
    parser.add_argument('--solver', default='cadical')
    parser.add_argument('--checker', default='./square_rup')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    n = args.dimension
    limit = {5: 15, 6: 21}[n]
    todo = list(cases(n, limit))
    print(n, limit, len(todo), 'cases', flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        for i in range(len(todo))[args.start:args.stop]:
            f = formula(n, limit, *todo[i])
            print(i, *todo[i], len(f.names), len(f.clauses),
                  replay(f, Path(tmp)/'cube.cnf', args.solver, args.checker), flush=True)


if __name__ == '__main__':
    main()

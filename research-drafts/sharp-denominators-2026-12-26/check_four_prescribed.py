"""Finite checks for the path matching construction at degree four."""

from itertools import product
from random import Random

from check_four_paths import best, check, letters


def alternating(m, h, bit):
    return [bit ^ ((j-h) % 2) for j in range(m+2)]


def maximum(y, p, extra=(), deleted=()):
    return best(y, p, 1, extra=extra, deleted=deleted)


def check_prefixes(m):
    # A signal determines only the pin at the left end and an alternating
    # prefix. When the final bit vanishes every alternative adds that site.
    for j, bit in product(range(1, m), range(2)):
        p = [0]*j+[1]*(m-j)
        y = alternating(m, j, bit)[:j+1]+[0]*(m+1-j)
        peak = sum(y[1:-1])
        assert maximum(y, p)[0] == peak
        assert maximum(y, p, extra=() if bit else {j}) == (peak, 1)
    # Single exceptional inputs, the two receiving rules, and a digit test.
    for h, bit in product(range(1, m+1), range(2)):
        p = [0]*m
        p[h-1] = bit
        for chosen in range(2):
            y = alternating(m, h, chosen)
            opt, mult = maximum(y, p)
            if bit and chosen:
                assert opt < m//2
            else:
                assert (opt, mult) == (m//2, 1)
        p = [1]*m
        p[h-1] = bit
        y = [0]*(m+2)
        y[h] = 1-bit
        assert maximum(y, p) == (1-bit, 1)


def check_lattice(m):
    # In one layer the off-path contributions in the lattice construction
    # are multiples of full alternating differences. Eliminate those first.
    for a in letters:
        b, c = [x for x in letters if x != a]
        base = [b if j % 2 == 0 else c for j in range(m+2)]
        p = [a]*m
        columns = []
        for endpoint in (0, m+1):
            y = base[:]
            y[endpoint] = a
            check(y, p, {1 if endpoint == 0 else m: base[endpoint]})
            columns.append([int(x == a)-int(z == a) for x, z in zip(y, base)])
        for j in range(1, m+1):
            v = [(-1)**i if i <= j else 0 for i in range(m+2)]
            if j == m:
                v[m+1] = (-1)**(m+1)
            columns.append(v)
        # Integer pivots in order of the two pins then the successive sites.
        pivots = [0, m+1]+list(range(1, m+1))
        for j, (v, i) in enumerate(zip(columns, pivots)):
            assert abs(v[i]) == 1 and sum(map(abs, v)) == 1
            for w in columns[j+1:]:
                scale = w[i]*v[i]
                for h in range(m+2):
                    w[h] -= scale*v[h]


def check_lift(m, r):
    rng = Random(200)
    groups = 2
    # A small test of triangularity. Each of m-1 prefix inputs contributes
    # its own signal and exactly one opposite response through a permutation.
    edges = []
    slots = [(j, i) for j in range(groups) for i in range(1, m+1)]
    rng.shuffle(slots)
    for group, j in product(range(groups), range(1, m)):
        perm = rng.sample(range(r), r)
        edges.append((group, j, *slots.pop(), perm))
    incoming = [[[0]*m for _ in range(r)] for _ in range(groups)]
    for _ in range(5):
        desired = [[row[:] for row in paths] for paths in incoming]
        nxt = [[[0]*m for _ in range(r)] for _ in range(groups)]
        signals = {}
        for group, j, target, h, perm in edges:
            v = [rng.randrange(-5, 6) for _ in range(r-1)]
            v.append(-sum(v))
            signals[group, j] = v
            for i, delta in enumerate(v):
                for l in range(j):
                    desired[group][i][l] += (-1)**(j-l-1)*delta
                nxt[target][perm[i]][h-1] -= delta
        for group, i in product(range(groups), range(r)):
            a = rng.randrange(-20, 21)
            for l in range(m):
                desired[group][i][l] += (-1)**l*a
            row = [x-y for x, y in zip(desired[group][i], incoming[group][i])]
            for j in range(1, m):
                assert row[j-1]+row[j] == signals[group, j][i]
        assert sum(sum(v) for paths in desired for v in paths) == 0
        incoming = nxt


def check_digits():
    rng = Random(2026)
    r, n, alphabet = 31, 24, 4
    shifts = [i % alphabet for i in range(n)]
    tags = [i % alphabet for i in range(r)]
    for correct in ([1]*n, [i//6 for i in range(n)], [(2*i+1) % 4 for i in range(n)]):
        slots = rng.sample(range(r), r)
        perm = []
        for i, value in enumerate(correct):
            t = next(t for t in slots if tags[t] == (value ^ shifts[i]))
            perm.append(t)
            slots.remove(t)
        perm += slots
        for i, report in product(range(r), range(alphabet)):
            send = [i < n and j == i for j in range(r)]
            receive = [i < n and tag != (report ^ shifts[i]) for tag in tags]
            collisions = sum(x and receive[l] for x, l in zip(send, perm))
            assert collisions == (i < n and report != correct[i])
    for Q in [13, 20, 101]:
        for m in [4, 6]:
            counts = [rng.randrange(Q+1) for _ in range(m)]
            choices = [rng.randrange(2) for _ in range(m)]
            odd = sum(x if b else Q-x for x, b in zip(counts, choices))
            correction = m*Q-odd
            assert 0 <= correction <= m*Q
            assert odd+correction == m*Q
            assert (m*Q-odd)+(m*Q-correction) == m*Q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    for m in range(4, 26, 2):
        check_prefixes(m)
        check_lattice(m)
        check_lift(m, 31)
    check_digits()
    print("prefixes, digit tests, integer pivots and matched responses verified")

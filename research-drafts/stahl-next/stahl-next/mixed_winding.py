"""Finite checks of the angle and area identities in Mixed-Winding.md."""
from collections import Counter
from itertools import product
from math import prod


def run(length=3):
    patterns = range(1 << length)
    bits = [[(x >> i) & 1 for i in range(length)] for x in patterns]

    def compare(a, b):
        s, v = 0, 1
        for i, j in zip(bits[a], bits[b]):
            s += v*i
            v *= 1-i-j
        return s

    T = [[compare(a, b) for b in patterns] for a in patterns]
    for a, b in product(patterns, repeat=2):
        assert T[a][b] in (0, 1)
        assert a == b or T[a][b]+T[b][a] == 1

    # Every sampled slot can occur in at most one factor of a term.
    monomials = []
    for last in range(length):
        for word in product(range(3), repeat=last):
            left = [i for i in range(last) if word[i] == 1]+[last]
            right = [i for i in range(last) if word[i] == 2]
            for i, j in product(left, right):
                if i < j:
                    monomials.append(((-1)**(len(left)+len(right)-1),
                                      left, right, i, j))

    def one(xs, i, e):
        v, w = e
        return (bits[w][i]-bits[v][i])*prod(bits[v][j] for j in xs if j != i)

    edges = [(a, c) for a, c in product(patterns, repeat=2)
             if (a ^ c).bit_count() <= 1]
    K, U = {}, {}
    for e, f in product(edges, repeat=2):
        (a, c), (b, d) = e, f
        K[e, f] = T[c][d]-T[a][d]-T[c][b]+T[a][b]
        U[e, f] = sum(s*one(xs, i, e)*one(ys, j, f)
                      for s, xs, ys, i, j in monomials)
        assert U[e, f] == (K[e, f] if (a ^ c) < (b ^ d) else 0)
        if a ^ c == b ^ d:
            assert K[e, f] == 0

    def twice(ef):
        (a, c), (b, d) = ef
        return (T[c][b]-T[a][b]+T[c][d]-T[a][d]+
                T[d][a]-T[b][a]+T[d][c]-T[b][c])

    def skew(e, f):
        return U[e, f]-U[f, e]

    def pair(e, f):
        return U[e[0], f[1]]+U[e[1], f[0]]

    for e, f in product(edges, repeat=2):
        if set(e).isdisjoint(f):
            assert skew(e, f) == K[e, f]
            assert (twice((e, f))+2*pair((e, f), (e, f))-
                    2*(T[e[1]][f[1]]-T[e[0]][f[0]])) % 4 == 0

    walks = {}
    for a in product(patterns, repeat=4):
        es = tuple(zip(a, a[1:]+a[:1]))
        if all(e in edges for e in es):
            walks[a] = es
    counts = Counter()
    for a, b in product(walks, repeat=2):
        steps = list(zip(walks[a], walks[b]))
        score = sum(twice(e) for e in steps)
        for i, e in enumerate(steps):
            score += pair(e, steps[(i+1) % 4])-pair(e, steps[i-1])
        assert abs(score) <= 48
        if score:
            counts["nonzero"] += 1
            assert set(a).intersection(b) or len(set(a)) == 4 or len(set(b)) == 4
            moves = [(x ^ y) | (z ^ w) for (x, y), (z, w) in steps]
            assert any(i and j and (i | j).bit_count() >= 2
                       for i, j in zip(moves, moves[1:]+moves[:1]))
    print(length, "slots,", len(monomials), "ordered terms,",
          len(walks)**2, "square pairs,", counts["nonzero"], "nonzero")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for n in (1, 2, 3):
        run(n)

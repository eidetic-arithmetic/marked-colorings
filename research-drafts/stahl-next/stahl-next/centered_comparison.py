"""Exact identities for Centered-Comparison and the two-path bound.

Run python3 -B centered_comparison.py from this folder. These tests cover
small finite identities. The norm estimates are proved in the notes.
"""

from fractions import Fraction as Q
from itertools import product
from math import prod


def comparison(n):
    vertices = range(1 << n)
    bits = [[a >> i & 1 for i in range(n)] for a in vertices]
    signs = [[1 - 2*v for v in row] for row in bits]
    edges = [(a, b) for a, b in product(vertices, repeat=2)
             if n <= 4 or (a ^ b).bit_count() <= 1]
    index = {e: i for i, e in enumerate(edges)}
    scale = 1 << (n-1)

    def compare(a, b):
        value, prev = 0, 1
        for r, s in zip(bits[a], bits[b]):
            value += prev*r
            prev *= 1-r-s
        return value

    def readings(slots, distinguished, last=None):
        rest = set(slots) - {distinguished}
        data = []
        for a, b in edges:
            change = (signs[b][distinguished] - signs[a][distinguished])//2
            if any(bits[a][k] != bits[b][k] for k in rest):
                change = 0
            if last is not None:
                if bits[a][last] != bits[b][last]:
                    change = 0
                change *= bits[a][last]
            data.append(change*prod(signs[a][k] for k in rest))
        for r, (a, b) in enumerate(edges):
            assert data[r] == -data[index[b, a]] and abs(data[r]) <= 1
        return data

    table = [[compare(a, b) for b in vertices] for a in vertices]
    for a, b in product(vertices, repeat=2):
        assert table[a][b] in (0, 1)
        assert a == b or table[a][b] + table[b][a] == 1

    # A term at t on side A contains the extra terminal bit A_t.
    expanded = [[0 for _ in vertices] for _ in vertices]
    u = [[0]*len(edges) for _ in edges]
    count, mass, fractional = 0, 0, False
    for t in range(n):
        for word in product(range(2), repeat=t):
            left = [r for r in range(t) if not word[r]]
            right = [r for r in range(t) if word[r]]
            factor = scale >> t
            for a, b in product(vertices, repeat=2):
                expanded[a][b] += (factor*bits[a][t] *
                                   prod(signs[a][r] for r in left) *
                                   prod(signs[b][r] for r in right))
            for i, j in product(left, right):
                if i >= j:
                    continue
                count += 1
                mass += 4*factor
                a = readings(left, i, t)
                b = readings(right, j)
                nzb = [(y, v) for y, v in enumerate(b) if v]
                for x, v in enumerate(a):
                    if not v:
                        continue
                    for y, w in nzb:
                        piece = 4*factor*v*w
                        fractional |= bool(piece % scale)
                        u[x][y] += piece
    assert expanded == [[scale*v for v in row] for row in table]
    assert mass <= 4*n**3*scale
    assert fractional == (n >= 4)

    elementary = [(i, a, b) for i, (a, b) in enumerate(edges)
                  if (a ^ b).bit_count() <= 1]
    for r, a, c in elementary:
        for s, b, d in elementary:
            mixed = table[c][d] - table[a][d] - table[c][b] + table[a][b]
            expected = mixed if (a ^ c) < (b ^ d) else 0
            assert u[r][s] == scale*expected
            if (a ^ c) == (b ^ d):
                assert mixed == 0
            if {a, c}.isdisjoint({b, d}):
                assert u[r][s] - u[s][r] == scale*mixed
                twice = (table[c][b] - table[a][b] + table[c][d] - table[a][d]
                         + table[d][a] - table[b][a] + table[d][c] - table[b][c])
                residual = twice - 2*(table[c][d] - table[a][b])
                assert (scale*residual + 2*(u[r][s]+u[s][r])) % (4*scale) == 0

    # At fixed second step in slot j one may freeze the first j-bit,
    # even for a non-elementary first step. Path increments from a
    # common base are integral, despite fractional summands.
    for s, b, d in elementary:
        if b == d:
            continue
        bit = b ^ d
        for r, (a, c) in enumerate(edges):
            assert u[r][s] == u[index[a & ~bit, c & ~bit]][s]
        for a in vertices:
            accumulated, v = 0, 0
            for j in range(n):
                w = v | (a & (1 << j))
                accumulated += u[index[v, w]][s]
                v = w
            assert accumulated % scale == 0
    print(n, "slots,", count, "terms, mass", Q(mass, scale),
          "elementary pairs", len(elementary)**2, "fractional", fractional)


def paths():
    tested = 0
    for vertices in product(range(-3, 4), repeat=3):
        p = (0,) + vertices
        dp = [p[(i+1) % 4] - p[i] for i in range(4)]
        for a in product(range(-1, 2), repeat=4):
            e = [abs(v-w) for v, w in zip(dp, a)]
            assert abs(sum(p)) <= 4*(1 + e[0] + e[3] + min(e[1], e[2]))
            tested += 1
    for b in product(range(4), repeat=4):
        for e1, e2 in product(range(4), repeat=2):
            assert min(e1, e2)*sum(b) <= e1*(b[0]+b[2]) + e2*(b[1]+b[3])
    print("anchored squares", tested)


def scales():
    # Write each bound as rho^r l^h, up to absolute factors.
    for power, extra in [(3, Q(9, 2)), (2, 3), (2, 4), (1, 0)]:
        r, h = 1 - Q(power, 3), extra - Q(7*power, 4)
        assert r > 0 or (r == 0 and h < 0)
    assert Q(9, 2) - Q(21, 4) == -Q(3, 4)
    assert -Q(7, 2) - 3 == -Q(13, 2)
    print("rate checks passed")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for size in range(1, 7):
        comparison(size)
    paths()
    scales()

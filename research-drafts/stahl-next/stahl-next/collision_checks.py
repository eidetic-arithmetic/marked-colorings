"""Exact finite checks for Beyond-Square-Root and Gaussian-Collision.

Run python3 -B collision_checks.py. Analytic limits are proved in the notes.
"""

from fractions import Fraction as F
from itertools import permutations, product
from math import comb, factorial


def square_test():
    points = tuple(product((-1, 1), repeat=2))
    checked = 0
    for v in product(points, repeat=4):
        sides = list(zip(v, v[1:]+v[:1]))
        moves = [{i for i in range(2) if a[i] != b[i]} for a, b in sides]
        area = sum((a[0]+b[0])*(a[1]-b[1]) for a, b in sides)
        if area == 0:
            continue
        for exceptional in product((False, True), repeat=4):
            if any(not e and len(m) > 1 for e, m in zip(exceptional, moves)):
                continue
            if not any(exceptional) and all(
                    len(moves[i]) == 1 and moves[i] != moves[i-1] for i in range(4)):
                continue
            checked += 1
            assert any(exceptional[i] and c in moves[i] and 1-c in moves[(i+d) % 4]
                       for i, c, d in product(range(4), range(2), (-1, 1)))
    print("nonzero admissible square charges", checked)


def transversal_test():
    for t in range(2, 7):
        choices = list(product((-1, 1), repeat=t))
        totals = [0]*(t+1)
        for pi in permutations(range(t)):
            for b in choices:
                value = 1
                for i in range(t):
                    value *= (b[i]+b[pi[i]])//2
                    totals[i+1] += value
        for j in range(1, t+1):
            expected = (F(0) if j % 2 else
                        F(comb(j, j//2), (1 << j)*comb(t, j//2)))
            assert F(totals[j], (1 << t)*factorial(t)) == expected <= F(1, t)
    print("two-transversal multipliers through t=6 passed")


def cube_test():
    for n in (3, 4, 5):
        indices = range(1 << n)
        axes = range(n)

        def derivative(v, i):
            return [(v[x]-v[x ^ (1 << i)])*F(1, 2) for x in indices]

        def walsh(v, multiplier):
            def sign(x, y):
                return 1-2*((x & y).bit_count() % 2)
            coeff = [F(sum(a*sign(x, s) for x, a in enumerate(v)), 1 << n)
                     * multiplier(s.bit_count()) for s in indices]
            return [sum(coeff[s]*sign(x, s) for s in indices) for x in indices]

        def inverse(v):
            return walsh(v, lambda k: F(1, k) if k else 0)

        def noise(v):
            return walsh(v, lambda k: F(3, 5)**k)

        def combine(*arrays):
            return [sum(t) for t in zip(*arrays)]

        f = [1-2*int((x*x+3*x+1) % 7 < 3) for x in indices]
        g = [1-2*int((x*x+4*x+3) % 11 < 6) for x in indices]
        w = []
        for i in axes:
            df = derivative(f, i)
            dg = derivative(g, i)
            assert noise(dg) == derivative(noise(g), i)
            w.append([(f[x]-df[x])*dg[x] for x in indices])
        p = inverse(combine(*(derivative(w[i], i) for i in axes)))
        for j in axes:
            terms = []
            for i in axes:
                a = [u-v for u, v in zip(derivative(w[j], i), derivative(w[i], j))]
                h = []
                for x in indices:
                    base = x & ~((1 << i) | (1 << j))
                    pick = (base+3*min(i, j)+max(i, j)) % 4
                    u, v = sorted((i, j))
                    corner = base | ((pick & 1) << u) | ((pick >> 1) << v)
                    h.append(a[x] if x == corner else 0)
                assert a == [4*t for t in derivative(derivative(h, i), j)]
                terms.append(inverse(derivative(h, i)))
            residual = [u-v for u, v in zip(w[j], derivative(p, j))]
            assert residual == [4*a for a in derivative(combine(*terms), j)]
            assert noise(residual) == [u-v for u, v in zip(noise(w[j]),
                                                           derivative(noise(p), j))]
    print("corner projection, potential and smoothing passed")


def balanced_test():
    for m in range(3, 45):
        for t in range(2, m):
            for ell in range(t//2+1):
                ratios = [F(comb(2*t-ell, t-j)*comb(2*m, m),
                            comb(2*t, t)*comb(2*m-ell, m-j)) for j in range(ell+1)]
                assert max(ratios) == ratios[ell//2] < 2
                for j, (x, y) in enumerate(zip(ratios, ratios[1:])):
                    assert y/x == F((t-j)*(m-ell+j+1), (t-ell+j+1)*(m-j))
    print("balanced pattern ratios through m=44 passed")


if __name__ == "__main__":
    square_test()
    transversal_test()
    cube_test()
    balanced_test()

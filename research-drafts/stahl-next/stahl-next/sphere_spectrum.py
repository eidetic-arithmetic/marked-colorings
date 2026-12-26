"""Exact integer-weight linear combinations for Sphere-Spectrum.md."""
from fractions import Fraction as F
from math import comb

# Each row gives d, m, lambda, and the nonzero sphere coefficients.
# Double every coefficient in the row for 127, including the local one.
rows = [
    (2, 23, -140, {11: 750}),
    (2, 24,    0, {12: 800}),
    (3, 41, -280, {11: 1300, 21: 800}),
    (3, 42,   10, {12: 1140, 15: 740, 16: 280}),
    (4, 64, -350, {13: 2050, 27: 1700}),
    (4, 65,   14, {10: 580, 11: 240, 17: 1670, 25: 280, 32: 630, 33: 440}),
    (5, 92,   15, {10: 900, 19: 2000, 36: 2850}),
    (5, 93,   10, {10: 600, 13: 1040, 25: 1580, 30: 1300, 47: 1340}),
    (6, 125, -32, {10: 800, 15: 1150, 31: 3650, 63: 2550}),
    (6, 126,  14, {10: 825, 15: 1025, 29: 3270, 55: 3140}),
    (6, 127,  28, {1: 39, 10: 2143, 15: 2997, 32: 2526, 33: 4986,
                   47: 1943, 63: 4483}),
    (7, 163, -580, {8: 350, 15: 1700, 27: 2600, 59: 6250}),
    (7, 164,  10, {10: 900, 15: 1000, 33: 4750, 76: 4350}),
    (7, 165,  14, {10: 575, 17: 2415, 41: 1975, 42: 2250, 61: 1470, 83: 2405}),
]


def spectral(m, j, i):
    v = sum((-1)**s * comb(j, s) * comb(m-j, i-s)**2
            for s in range(min(i, j)+1))
    return (1 - F(v, comb(m, i)**2)) / 2


def sphere(m, a, i):
    n = m+1
    # Direct mean on splitting the extensions into i and n-i choices.
    v = sum(comb(a, y) * comb(n-a, i-y) * abs(n*y - a*i)
            for y in range(i+1))
    return F(v, comb(n, i)*i*(n-i))


def verify(d, m, lam, w):
    t = 2 if m == 127 else 1
    assert all(1 <= r <= m and c > 0 for r, c in w.items())
    price = F(866*t + sum(w.values()), m)
    upper = []
    for j in range(1, m+1, 2):
        b = {i: spectral(m, j, i) for i in
             {1, 2, 3, 4, *w, *(r-1 for r in w)}}
        v = t*(-12*b[1] - 85*b[2] - 80*b[3] + 322*b[4])
        v += sum(c*(b[r] - b[r-1]) for r, c in w.items())
        assert v == price if j == 1 else v > price
        upper.append(t*(162 + 29*b[1] - 72*b[2] + 48*b[3] + 101*b[4])
                     - lam*b[1])
    second = max(lam*sphere(m, a, 1) +
                 sum(c*sphere(m, a, r) for r, c in w.items())
                 for a in range((m+1)//2+1))
    bound = (max(upper) + second) / price
    assert bound < 2*d+1
    print(m, "upper in millionths", -(-10**6 * bound // 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for row in rows:
        verify(*row)

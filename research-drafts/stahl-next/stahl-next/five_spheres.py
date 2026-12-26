"""Five-cube and sphere bounds, verified with exact fractions."""
from fractions import Fraction as F
from pathlib import Path
from sphere_spectrum import spectral, sphere

# d, m, lambda, nonzero sphere weights. The local inequality has weight 100.
rows = [
    (2, 25, 1, {12: 550, 13: 500}),
    (3, 43, 1, {11: 850, 12: 1050, 21: 1100}),
    (4, 66, 2, {12: 1450, 13: 1200, 29: 2650}),
    (5, 94, 2, {12: 2440, 31: 4680, 41: 980}),
    (5, 95, 2, {12: 1600, 15: 1250, 29: 2350, 35: 1600, 47: 1400}),
    (6, 128, 2, {12: 1500, 15: 1600, 35: 4900, 55: 3500}),
    (6, 129, 2, {10: 260, 12: 1240, 15: 360, 17: 1360, 32: 200, 33: 2760,
                 34: 780, 39: 520, 42: 80, 44: 500, 49: 1040, 64: 360, 65: 2160}),
    (7, 166, 2, {12: 2050, 19: 1050, 33: 5450, 71: 6750}),
    (7, 167, 2, {12: 1700, 17: 1700, 31: 2400, 41: 2100, 63: 7500}),
]


def verify(d, m, lam, w):
    assert all(1 <= r <= m and v > 0 for r, v in w.items())
    even = max(sum(v*spectral(m-1, j, i) for i, v in enumerate(c, 1))
               for j in range(0, m, 2))
    price = F(1300 + sum(w.values()), m)
    upper = []
    for j in range(1, m+1, 2):
        p = {i: spectral(m, j, i) for i in
             {1, 2, 3, 4, 5, *w, *(r-1 for r in w)}}
        v = (a[0]*p[1] + a[1]*p[2] + a[2]*(2*p[5] - p[1] - p[4])
             + a[3]*(2*p[5] - p[2] - p[3]))
        v += sum(z*(p[r] - p[r-1]) for r, z in w.items())
        assert v == price if j == 1 else v > price
        upper.append(b[0] + F(1, 5) + even + sum(b[i]*p[i] for i in range(1, 6))
                     - lam*p[1])
    second = max(lam*sphere(m, h, 1) +
                 sum(v*sphere(m, h, r) for r, v in w.items())
                 for h in range((m+1)//2+1))
    bound = (max(upper) + second) / price
    assert bound < 2*d+1
    print(m, "upper in millionths", -(-10**6 * bound // 1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    with Path(__file__).with_name("thirteen_cubes.txt").open() as source:
        a, b, _, c = [[F(int(x), 10**10) for x in next(source).split()]
                      for _ in range(4)]
    assert (len(a), len(b), len(c)) == (4, 6, 4)
    for row in rows:
        verify(*row)

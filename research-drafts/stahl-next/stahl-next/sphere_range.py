"""Integer checks for Sphere-Range.md. No external inputs."""
from math import comb, isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def endpoint(m):
    """Upper bound for 2 G_4 in units of 1/K."""
    if m >= 23:
        return 177 * K // 80 + (K + m - 1) // m
    scale = 80
    for r in range(1, 5):
        scale *= comb(m, r) ** 2
    vals = [scale * 2 // 5 for j in range(m+1)]
    for r, coeff in enumerate((16, 4, 4, 5), 1):
        d = comb(m, r) ** 2
        for j in range(m+1):
            z = sum((-1)**t * comb(j, t) * comb(m-j, r-t)**2
                    for t in range(min(r, j)+1))
            vals[j] += coeff * (d - z) * (scale // (16*d))
    return (max(vals)*K + scale - 1) // scale


def finite():
    choose = [[comb(i, j) for j in range(i+1)] for i in range(401)]
    slack, total = K, 0
    for m in range(8, 400):
        n = m+1
        middle = 0
        for a in range(n//2+1):
            y = 0
            if a:
                for r in range(5, n//2+1):
                    b = a*r//n
                    term = 2 * choose[r-1][b] * choose[n-r-1][a-b-1]
                    y += term if 2*r == n else 2*term
            den = choose[n][a]
            middle = max(middle, (y*K + den - 1) // den)
            total += 1
        t = isqrt(314159265*m*K//2) - K - endpoint(m) - middle
        assert t > 0
        if t < slack:
            slack, where = t, m
    print("finite:", total, "tests, minimum slack", slack, "at", where)


def mesh():
    B = 20000
    # Lower approximations to r^(-3/2) in units of 1/K.
    weight = {r: isqrt(K*K//r**3) for r in range(5, 161)}
    least = K * (2*B)**2
    for i in range(2*B//5, B//2):
        total = 0
        for r, w in weight.items():
            gap = max(0, abs(((2*i+1)*r) % (2*B) - B) - r)
            total += gap*gap*w
        least = min(least, total)
    assert 1276*least >= 69*(2*B)**2*K
    print("mesh: minimum numerator", least)


K = 10**8
if __name__ == "__main__":
    finite()
    mesh()

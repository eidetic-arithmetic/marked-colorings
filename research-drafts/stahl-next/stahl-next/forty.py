"""Two stages of vertex cloning for marked five-set demand. See forty.md."""
from functools import cache
from math import comb as C
from fractions import Fraction

PRICE = 2290
SCALE = 100000
CAP = 11451

# Coefficients of independent-set counts of sizes 1 to 5 in the zero group.
# We recompute all intercepts by minimizing over balanced clique partitions.
SLOPES = {
    1: [
        (341400000, -66714286, 9220408, -1212989, 94284),
        (6913268276, -226552457, 1172158, -30414, 83126),
        (1753448062, -146602713, 9139154, -267888, -107306),
        (-229000000, -6869125, 4743911, -1198260, 144572),
        (538000000, -83760714, 10221064, -1074115, -5459),
        (-889866552, 156296398, -24792490, 1975670, 0),
        (56200000, -37612245, 6725948, -1070316, 94189),
        (1126980000, -119172500, 9781392, -650182, 0),
    ],
    2: [
        (2122154545, -102858042, 2224088, -32972, 0),
        (-335637500, 32190625, -5208854, 429402, 0),
        (832828571, -76592063, 5042641, -182707, -91937),
    ],
    3: [
        (-229000000, -404580, 2214173, -635310, 70185),
        (807412500, -60534470, 2907456, -92572, -60883),
        (-439985303, 54682727, -8301758, 0, 0),
    ],
    4: [
        (-235692933, 2224471, 1453379, -499079, 56014),
        (905613806, -51900498, 1514396, -162324, 27457),
        (-400041591, 45096818, -6697110, 0, 0),
        (508300000, -44995000, 2541680, -139619, -50594),
    ],
}

# Ending at t = 40-z. Zero uses the edge count. Negative uses the triangle correction.
TESTS = {
    1: [-4, -5, -6, -7, -7, 10, 12, 13, 14, 14, 14, 15, 15, 15, 16, 17, 18, 19, 20, 21, 22, 23, 25],
    2: [11, 12, 13, 0, 0, 0, 15, 16, 18, 18, 18, 19, 21, 21, 21, 0, 0, 0, 19],
    3: [-6, 9, 11, 12, 12, 13, -13, -13, 14, -14, -14, -14, -14, -14, -14, -14, -14, -14],
    4: [-7, -9, -10, -10, -11, -12, -13, -13, 0, -13, -13, -13, -13, -13, -14, -14, -14],
}


def extend(a, s):
    """Add one clique on s vertices, retaining degrees through five."""
    return (1, a[1]+s, a[2]+s*a[1], a[3]+s*a[2], a[4]+s*a[3], a[5]+s*a[4])


EMPTY = (1, 0, 0, 0, 0, 0)


@cache
def balanced(n):
    if not n:
        return [EMPTY]
    rows = []
    for j in range(1, n+1):
        q, r = divmod(n, j)
        a = EMPTY
        for k in range(j):
            a = extend(a, q+(k < r))
        rows.append(a)
    return rows


def profiles(n, limit, a=EMPTY):
    """All clique partitions. The largest part is chosen first."""
    if not n:
        yield a
    for s in range(1, min(limit, n)+1):
        yield from profiles(n-s, s, extend(a, s))


def dot(w, a):
    return w[0]*a[1] + w[1]*a[2] + w[2]*a[3] + w[3]*a[4] + w[4]*a[5]


def affine_bounds(z, m, price, slopes):
    """Scaled lower bounds on I_5 + pE + z(pR + J_1)."""
    values = []
    for t in range(m+1):
        for a in balanced(t):
            for b in balanced(m-t):
                edges = C(t, 2) + C(m-t, 2) - a[2] - b[2]
                independent = sum(a[i]*b[5-i] for i in range(6))
                marked = (m-t)*min(price+a[3], 2*price)
                values.append((a, independent + price*edges + z*marked))
    return [(w, min(SCALE*v-z*dot(w, a) for a, v in values)) for w in slopes[z]]


def zero_bound(t, s):
    """Return a denominator and numerator coefficients for the zero group."""
    if not s:
        # 2 C(t,4) - C(t-2,2) E_0
        return 1, (-4*C(t, 4), C(t-2, 2), 0, 0, 0)
    k = abs(s)
    factor = Fraction(0)
    if s < 0:
        factor = min(Fraction(3*(r-k), r*(r-1)) for r in range(k+2, t-1))
    u, v = factor.numerator, factor.denominator
    return v, (0, -v*C(k+1, 2), 3*v*k, -4*v-2*u*(k-1), 10*u)


def zero_test(t, test, price, z):
    """Give each repeated edge a budget of price/z at this mark."""
    tests = test if isinstance(test, tuple) else (test,)
    eta = min(Fraction(1), Fraction(price, z*C(t-2, 2)))
    row = [Fraction(0) for _ in range(5)]
    row[3] = 2*(1-eta)
    for s in tests:
        v, w = (1, (0, 0, 0, 2, 0)) if s == 99 else zero_bound(t, s)
        for i, x in enumerate(w):
            row[i] += eta*Fraction(x, len(tests)*v)
    from math import lcm
    d = lcm(*(x.denominator for x in row))
    return d, tuple(int(x*d) for x in row)


def unit_bound(z, profile, n=40, price=PRICE, cap=CAP, slopes=SLOPES, tests=TESTS):
    m = n-z
    lines = affine_bounds(z, m, price, slopes)
    first = m+1-len(tests[z])
    bill = (n-9+z)*cap
    # Smaller t have at least m-first+1 crossing occurrences for this mark.
    margin = min(i+price*e for e, i in profile(m)) + z*price*(m-first+1) - bill
    for t, s in enumerate(tests[z], first):
        v, (c, b2, b3, b4, b5) = zero_test(t, s, price, z)
        for a in profiles(t, t):
            main = max(base+z*dot(w, a) for w, base in lines)
            extra = c+b2*a[2]+b3*a[3]+b4*a[4]+b5*a[5]
            gain = (main*v+z*SCALE*extra)//(SCALE*v) - bill
            margin = min(margin, gain)
    return margin


def verify(caps, profile, multi_crossing):
    # Every active unmarked or crossing pair costs PRICE.
    for t, size in enumerate(caps(40)):
        forced = C(39, 4) - C(39-t, 4)
        assert size-forced+t*PRICE <= CAP
    assert 3*PRICE <= CAP  # triangle
    for z in range(1, 5):
        margin = unit_bound(z, profile)
        assert margin > 141
        print(40, z, 'unit margin', margin)

    # (support, extra unit, maximum leaves at a mark, marked price, edge price, discount)
    rows = [
        (1, 1, 3, 4608, 20546785, 7095925),
        (2, 1, 3, 4855, 19507187, 5947193),
        (3, 1, 3, 4689, 16938938, 6368938),
        (4, 1, 3, 4262, 14820519, 5394220),
        (5, 0, 3, 4262, 12834315, 6452321),
        (6, 0, 4, 3701, 11761364, 3371080),
    ]
    for z, extra, leaves, y, p, u in rows:
        assert multi_crossing(40, z, y, p, u, extra, leaves) > 141*10000
    return {(40, z, z) for z in range(1, 7)} | {(40, z+1, z) for z in range(1, 5)}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, profile, multi_crossing
    verify(caps, profile, multi_crossing)

"""Integer replay of the lower bound in Fourteen-Signs.md.

There is no optimizer here. Each test contributes directly to the
coefficient of the statistic on which it is evaluated.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations_with_replacement, product
from math import comb, isqrt, prod
from pathlib import Path
import json


# All endpoints are integers in units of 1/D. Only division by
# positive integers and square roots of nonnegative ratios are used.
D = 10**30
SCALE = 10**14


class Interval:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        self.lo, self.hi = lo, hi

    def __add__(self, x):
        if isinstance(x, int):
            return Interval(self.lo + D*x, self.hi + D*x)
        return Interval(self.lo + x.lo, self.hi + x.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        if isinstance(x, int):
            a, b = self.lo*x, self.hi*x
            return Interval(min(a, b), max(a, b))
        p = (self.lo*x.lo, self.lo*x.hi, self.hi*x.lo, self.hi*x.hi)
        return Interval(min(p)//D, -(-max(p)//D))

    __rmul__ = __mul__

    def __truediv__(self, n):
        assert isinstance(n, int) and n > 0
        return Interval(self.lo//n, -(-self.hi//n))

    def bound(self):
        return max(-self.lo, self.hi)


@cache
def ratio(n, d=1):
    assert d > 0
    return Interval(D*n//d, -(-D*n//d))


@cache
def root(n, d=1):
    assert n >= 0 and d > 0
    a = isqrt(n*D*D//d)
    return Interval(a, a + int(a*a*d != n*D*D))


def positive(mat):
    """Sylvester criterion by fraction-free elimination on integers."""
    n = len(mat)
    assert all(len(row) == n for row in mat)
    A = [row[:] for row in mat]
    assert all(A[i][j] == A[j][i] for i, j in product(range(n), repeat=2))
    last = 1
    for k in range(n):
        p = A[k][k]
        assert p > 0
        for i in range(k+1, n):
            for j in range(k+1, n):
                a, r = divmod(A[i][j]*p - A[i][k]*A[k][j], last)
                assert r == 0
                A[i][j] = a
        last = p


def read():
    path = Path(__file__).with_name
    data = json.loads(path('fourteen_lower.json').read_text())
    for key, n in [('one', 8), ('two', 36), ('extra', 8)]:
        assert len(data[key]) == n
        for mat in data[key]:
            positive(mat)
    assert data['mark'] >= 0

    def scale(x):
        if isinstance(x, list):
            return [scale(y) for y in x]
        assert type(x) is int
        return ratio(x, SCALE)
    data = {k: scale(v) for k, v in data.items()}
    with path('fourteen_cubes.txt').open() as f:
        b, _, _, _, d = [scale(list(map(int, next(f).split()))) for _ in range(5)]
    assert len(b) == 6 and len(d) == 18
    return data, b, d


def dims(n, e):
    return comb(n, e) - (comb(n, e-1) if e else 0)


def falling(n, r):
    return prod(range(n-r+1, n+1)) if n >= r else 0


@cache
def kernel(n, r, s, e, i):
    # Z_e on a pool of n points.
    assert e <= min(r, s, n-r, n-s)
    v = sum((-1)**k * comb(e, k) * falling(i, e-k)
            * falling(n-r-s+i, e-k) * falling(r-i, k) * falling(s-i, k)
            for k in range(e+1))
    b = prod(falling(x, e) for x in (r, s, n-r, n-s))
    return v*root(1, b)


@cache
def hyp(n, a, r, x):
    if not 0 <= x <= r or not 0 <= a <= n:
        return ratio(0)
    return ratio(comb(a, x)*comb(n-a, r-x), comb(n, r))


levels = tuple(range(1, 14, 2))
radii = (5, 6, 7)
labels = range(4)
coef = defaultdict(lambda: ratio(0))
aux = defaultdict(lambda: ratio(0))


@cache
def sign(j, t):
    assert 0 <= t <= 14
    return ratio(sum((-1)**a*comb(j, a)*comb(14-j, t-a)**2
                     for a in range(min(j, t)+1)), comb(14, t)**2)


def cut(j, t):
    return (1-sign(j, t))/2


def U(e, a, b):
    p, q = sorted((a, b))
    if e and p+q > 15:
        p, q = 15-q, 15-p
    return ('U', e, p, q)


def W(a):
    return ('W', min(a, 15-a))


def forms(k):
    for a in range(k+1):
        for s in range(k-a+1):
            for t in range(a+1):
                yield k-a-s, a-t, s, t


def rows(r):
    for n in forms(r):
        bound = 1 + next(i for i, v in enumerate(n) if v)
        for l in forms(15-r):
            if not any(l[bound+1:]):
                yield ('R', r, n, l)


R = {r: list(rows(r)) for r in (6, 7)}
assert [len(R[r]) for r in (6, 7)] == [3255, 3336]


def odd(t):
    return t[1]+t[3]


def minority(n, l):
    a = odd(n)+odd(l)
    if a <= 7:
        return a, odd(n), 1
    return 15-a, sum(n)-odd(n), -1


def objective(b, d):
    for j in levels:
        coef['h', j] -= b[0]+sum(b[i]*cut(j, i) for i in range(1, 6))
    for e in (0, 1):
        for a, c in product(range(e, 14+e), repeat=2):
            coef[U(e, a, c)] -= sum(
                d[9*e+3*i+j]*hyp(13, a-e, 2, i)*hyp(13, c-e, 2, j)
                for i, j in product(range(3), repeat=2))
    for t in R[6]:
        coef[t] += ratio(sum(y*t[2][y] for y in labels), 6)


def linear(prices):
    """Subtract priced left sides. Only the two normalizations have RHS 1."""
    price = iter(prices)
    v = next(price)
    for j in levels:
        coef['h', j] -= v
    v = next(price)
    for a in range(8):
        coef[W(a)] -= v
    for e in (0, 1):
        for a in range(e, 14+e):
            v = next(price)
            for b in range(e, 14+e):
                coef[U(e, a, b)] -= v
            coef[W(a)] += v*(15-a)*(a if e else 14-a)/210
    v = next(price)
    for a in range(8):
        coef[W(a)] -= v*2*a*(15-a)/210
    for j in levels:
        coef['h', j] += v*cut(j, 1)
    v = next(price)
    for e in (0, 1):
        for a, b in product(range(e, 14+e), repeat=2):
            coef[U(e, a, b)] -= v*((a+b-2*e)*13-2*(a-e)*(b-e))/169
    for j in levels:
        coef['h', j] += v*cut(j, 2)
    marg = defaultdict(dict)
    for r in (6, 7):
        cells = {}
        for t in R[r]:
            _, _, n, l = t
            a, x, _ = minority(n, l)
            if (a, x) not in cells:
                cells[a, x] = next(price)
                coef[W(a)] += cells[a, x]*hyp(15, a, r, x)
            coef[t] -= cells[a, x]
            for y in labels:
                marg[r-1, y][t] = ratio(n[y], r)
                marg[r, y][t] = ratio(l[y], 15-r)
        assert len(cells) == sum(min(a, r)+1 for a in range(8))
    for y in labels:
        v = next(price)
        for t, q in marg[6, y].items():
            coef[t] -= v*q*(1 if t[1] == 6 else -1)
            marg[6, y][t] = q/2
    for y in (0, 1):
        v = next(price)
        for t, q in marg[7, y].items():
            coef[t] -= v*(q-marg[7, 3-y][t])
    for r in radii:
        v = next(price)
        for y in (1, 3):
            for t, q in marg[r, y].items():
                coef[t] -= v*q
        for j in levels:
            coef['h', j] += v*cut(j, r)
    for r in (6, 7):
        for same, e in [(0, 1), (0, 0), (1, 1), (1, 0)]:
            coupling(price, r, same, e)
    assert next(price, None) is None
    return prices[0]+prices[1]


def coupling(price, r, same, e):
    """Couple two centered rows at one directed edge, retaining both labels.

    same = 0 means near then far. same = 1 means far then far,
    which becomes near then near in the reversed row.
    """
    def cell(part, a, x):
        t = r+part
        if not same and e:
            p, q = (r-x)*(a-x), x*(15-r-a+x)
            value = Fraction(p-q, p+q) if p+q else 0
        else:
            y = x+part*e
            value = Fraction(a-y, 15-t)-Fraction(y, t)
        return round(4*value)

    def side(part):
        t = r+part
        i = min(t, 15-t)
        parts = {}
        for row in R[i]:
            _, _, n, l = row
            if t > 7:
                n, l = l[::-1], n[::-1]
            a, x = odd(n)+odd(l), odd(n)
            u, v = (n, l) if not same else (n, n) if part else (l, l)
            for y, z in product(labels, repeat=2):
                if (y ^ z) % 2 != e:
                    continue
                count = u[y]*(v[z]-int(same and y == z))
                if not count:
                    continue
                b, k = (a, x) if y % 2 == 0 else (15-a, t-x)
                parts.setdefault((b, k-part*e, y, z), []).append(
                    (row, ratio(count, sum(u)*(sum(v)-same))))
        out = defaultdict(list)
        probs = defaultdict(lambda: defaultdict(lambda: ratio(0)))
        size = r-1+same*(1-part)
        for (a, x, y, z), rows_here in parts.items():
            assert hyp(13, a-e, size, x).lo > 0
            out[cell(part, a, x), y, z].extend(rows_here)
        for a in range(e, 14+e):
            for x in range(size+1):
                q = hyp(13, a-e, size, x)
                if q.hi:
                    probs[cell(part, a, x)][a] += q
        return out, probs

    left, p = side(0)
    right, q = side(1) if same else (left, p)
    for i, one in p.items():
        for j, two in q.items():
            if not same and j < i:
                continue
            v = next(price)
            for a, u in one.items():
                for b, w in two.items():
                    coef[U(e, a, b)] += v*u*w
            for y, z in product(labels, repeat=2):
                if (i, y, z) not in left or (j, y, z) not in right:
                    continue
                key = ('K', r, same, e, i, j, y, z)
                coef[key] -= v
                left[i, y, z].append((key, -1))
                if same or i != j:
                    right[j, y, z].append((key, -1))
    for laws in ([left, right] if same else [left]):
        for terms in laws.values():
            v = next(price)
            for key, a in terms:
                coef[key] -= v*a


@cache
def pair_spectrum(r, s, d, j):
    ans = ratio(0)
    for u in range(min(r, s)+1):
        avg = sum(hyp(13, 14-r, 14-s, v)*sign(j, 14-u-v)
                  for v in range(15-max(r, s)))
        ans += hyp(15, r, s, u)*kernel(15, r, s, d, u)*avg
    return dims(15, d)*ans


@cache
def one_projection(r, a, d, x):
    if a < d:
        return ratio(0)
    return root(dims(15, d))*kernel(15, r, a, d, x)


def one_pool(data):
    for d, G in enumerate(data['one']):
        rad = [r for r in (1, 6, 7) if r >= d]
        h = len(rad)
        assert len(G) == h+8
        for a in range(8):
            coef[W(a)] -= G[h+a][h+a]
        for i, r in enumerate(rad):
            for k, s in enumerate(rad):
                for j in levels:
                    coef['h', j] -= G[i][k]*pair_spectrum(r, s, d, j)
            if r == 1:
                for a in range(8):
                    val = ((15-a)*one_projection(r, a, d, 0)
                           - a*one_projection(r, a, d, 1))/15
                    coef[W(a)] -= 2*G[i][h+a]*val
            else:
                for t in R[r]:
                    a, x, sigma = minority(*t[2:])
                    coef[t] -= 2*sigma*G[i][h+a]*one_projection(r, a, d, x)

    # A square after conditioning on the seven outside points.
    w = data['mark']
    for j in levels:
        coef['h', j] -= w*sum(ratio(comb(7, k)*comb(6, k), comb(13, 7))*sign(j, k)
                              for k in range(7))
    for t in R[7]:
        a, x, sigma = minority(*t[2:])
        v = data['score'][a][x]
        coef[t] += w*(2*sigma*v-v*v)


def z(r, s, d, t):
    return kernel(14, r, s, d, t)


@cache
def transfer(r, s, d, e, j):
    # Orthogonal projection of the relative color signs in the two pools.
    return dims(14, d)*dims(14, e)*sum(
        hyp(14, r, s, a)*z(r, s, d, a)*hyp(14, r, s, b)*z(r, s, e, b)
        * sign(j, r+s-a-b) for a, b in product(range(min(r, s)+1), repeat=2))


def codes(v):
    return v[0]+v[1]+v[2]+v[3], v[0]-v[1]+v[2]-v[3], \
        v[0]+v[1]-v[2]-v[3], v[0]-v[1]-v[2]+v[3]


def atom(y, k):
    return (-1)**((y & k).bit_count())


def symmetric(kind, row, col):
    return kind, min(row, col), max(row, col)


def block(d, e):
    return min(d, e), max(d, e)


def mult(d, e):
    return 1+int(d != e)


@cache
def names(d, e):
    # The constant is stored once, at (5,0) in bidegree (0,0).
    rows = [(5, 0)] if d == e == 0 else []
    for r in radii:
        if r < max(d, e):
            continue
        for k in (1, 2, 3):
            if r < 7 or (d+e) % 2 == (k in (1, 2)):
                rows.append((r, k))
    rows.extend((r, 1) for r in range(max(1, d, e), 5))
    return rows


def N(d, e, i, j):
    return symmetric(('N', *block(d, e)), i, j)


def square_two(data, prices):
    for (d, e), G in zip(combinations_with_replacement(range(8), 2), data['two']):
        ids = names(d, e)
        assert len(ids) == len(G)
        for i, u in enumerate(ids):
            for k, v in enumerate(ids):
                aux[N(d, e, u, v)] -= G[i][k]
                if i > k or u[1] > 1 or v[1] > 1:
                    continue
                w = next(prices)
                aux[N(d, e, u, v)] -= w
                for j in levels:
                    if u[1] == 1:
                        alpha = transfer(u[0], v[0], d, e, j)
                    elif v[1] == 1:
                        alpha = sign(j, v[0])
                    else:
                        alpha = ratio(1)
                    coef['h', j] += w*mult(d, e)*alpha


def row_moments(prices):
    # V = one spot, J = two distinct spots on one side,
    # I = a nearer and a farther spot in this order.
    for r in radii:
        for kind in ('V', 'J', 'I'):
            s = r+(kind == 'I')
            if s > 7:
                continue
            pairs = {}
            for k, l in product(labels, repeat=2):
                if (r == s and k > l) or (k < 2 and l < 2):
                    continue
                if (kind == 'J' and not k) or (kind == 'I' and not k*l):
                    continue
                terms = []
                for d, e in combinations_with_replacement(range(r+1), 2):
                    u, v = (r, k), (s, l)
                    if u not in names(d, e) or v not in names(d, e):
                        continue
                    a = ratio(1)
                    if kind == 'J':
                        a = (z(r, r, d, r-1)+z(r, r, e, r-1))/2
                    if kind == 'I':
                        a = z(r, s, d, r)*z(r, s, e, r)
                    terms.append((N(d, e, u, v), a))
                if terms:
                    w = pairs[k, l] = next(prices)
                    for key, a in terms:
                        aux[key] -= w*a
            if kind == 'I':
                for t in R[s]:
                    h, g = codes(t[2]), codes(t[3])
                    coef[t] += sum(w*h[k]*g[l] for (k, l), w in pairs.items())/(s*(15-s))
            else:
                for a in R:
                    if a not in (r, r+1):
                        continue
                    for t in R[a]:
                        v = t[2] if a == r+1 else t[3]
                        h = codes(v)
                        den = sum(v)*(2 if r == 6 else 1)
                        if kind == 'V':
                            coef[t] += sum(w*h[k ^ l] for (k, l), w in pairs.items())/den
                        else:
                            coef[t] += sum(w*(h[k]*h[l]-h[k ^ l])
                                           for (k, l), w in pairs.items())/(den*(sum(v)-1))


def change_center(data):
    def expansion(k, s, a, b):
        factor = 1
        if s > 7:
            factor, s, a, b = -1, 14-s, r-a, r-b
        for d, e in combinations_with_replacement(range(min(r, s)+1), 2):
            u, v = (r, k), (s, 1) if s else (5, 0)
            if u in names(d, e) and v in names(d, e):
                val = (z(r, s, d, a)*z(r, s, e, b)+z(r, s, d, b)*z(r, s, e, a))/2
                yield N(d, e, u, v), factor*val
    for r, row in zip(radii, data['swap']):
        prices = iter(row)
        for s in range(8):
            for a, b in combinations_with_replacement(range(min(r, s)+1), 2):
                one = list(expansion(2, s, a, b))
                two = list(expansion(3, r+s-a-b, r-a, r-b))
                # This only selects which whole identities to price.
                if any(val.bound() > D//10**10 for _, val in one+two):
                    w = next(prices)
                    for key, val in one:
                        aux[key] += w*val
                    for key, val in two:
                        aux[key] -= w*val
        assert next(prices, None) is None


def V(d, e, u, a):
    return ('V', d, e, u, a)


def P(e, a):
    return ('P', 0 if e == 1 else e, a)


def support(e):
    return range(e, 15-e)


def profiles(prices):
    for e in range(5):
        if e != 1:
            for a in support(e):
                w = next(prices)
                coef[W(a)] += w*(15-a)/15
                aux[P(e, a)] -= w
        for r in radii:
            near, far = {}, {}
            for k in labels:
                u = (r, k)
                for a in support(e):
                    v = near[k, a] = far[k, a] = ratio(0)
                    if u in names(0, e):
                        w = next(prices)
                        aux[V(0, e, u, a)] -= w
                        if r == 5:
                            near[k, a] += w
                        else:
                            far[k, a] += w*r/14
                            near[k, a] += w*(14-r)/14
                    if u in names(1, e):
                        if r == 5:
                            # At radius five only the near side is known.
                            if u not in names(0, e):
                                w = next(prices)
                                near[k, a] += w
                            aux[V(1, e, u, a)] += w*root(r, 14-r)
                        else:
                            w = next(prices)
                            aux[V(1, e, u, a)] -= w
                            v = w*root(r*(14-r))/14
                            far[k, a] += v
                            near[k, a] -= v
            for is_far in (False, True):
                t = r if is_far else r+1
                if t == 5:
                    continue
                costs = far if is_far else near
                for row in R[min(t, 15-t)]:
                    n, l = row[2:]
                    if t == 8:
                        n, l = l[::-1], n[::-1]
                    spots = l if is_far else n
                    for y, count in enumerate(spots):
                        if not count:
                            continue
                        c = sum(n[1-y%2::2])
                        a = c+sum(l[1-y%2::2])
                        if a in support(e):
                            rate = sum(costs[k, a]*atom(y, k) for k in labels)
                            coef[row] += rate*count*root(dims(14, e))*z(a, r, e, c)/sum(spots)
    assert next(prices, None) is None


def beta_columns(prices):
    assert len(prices) == 4
    for (d, e), row in zip(product(range(2), repeat=2), prices):
        ids = names(d, e)
        assert len(row) == len(ids)
        for u, w in zip(ids, row):
            aux[N(d, e, u, (1, 1))] += w/mult(d, e)
            for a in support(e):
                v = -2*root(a*(14-a))/14 if e else ratio(14-2*a, 14)
                aux[V(d, e, u, a)] -= w*root(13**d)*v


def mixed(d, e, a, b, w):
    """Add w times T_de[a,b], directly in the U coordinates."""
    for t in (0, 1):
        if not t <= min(a, b) or max(a, b) > 13+t:
            continue
        v = w
        if e:
            v = v*(14*t-a)*root(1, a*(14-a))
        if d:
            v = v*(14*t-b)*root(1, b*(14-b))
        coef[U(t, a, b)] += v


def main_block(G, d, e, i=0):
    ids = names(d, e)
    for k, u in enumerate(ids):
        for j, v in enumerate(ids):
            aux[N(d, e, u, v)] -= G[i+k][i+j]/mult(d, e)


def cross_block(G, d, e, i, j):
    for k, u in enumerate(names(d, e)):
        for b, a in enumerate(support(e)):
            aux[V(d, e, u, a)] -= 2*G[i+k][j+b]*root(13**d)


def squares_exchange(mats):
    for e in (2, 3, 4):
        G = mats[e-2]
        i = len(names(0, e))
        j = i+len(names(1, e))
        assert len(G) == j+len(support(e))
        main_block(G, 0, e)
        main_block(G, 1, e, i)
        cross_block(G, 0, e, 0, j)
        cross_block(G, 1, e, i, j)
        for b, a in enumerate(support(e)):
            aux[P(e, a)] -= G[j+b][j+b]

    # Equal bidegrees split into the symmetric and antisymmetric parts.
    for e in (0, 1):
        F, G = mats[3+3*e:5+3*e]
        n = len(names(e, e))
        assert len(F) == len(support(e)) and len(G) == n+len(F)
        main_block(G, e, e)
        cross_block(G, e, e, 0, n)
        for i, a in enumerate(support(e)):
            for j, b in enumerate(support(e)):
                p, q = F[i][j], G[n+i][n+j]/2
                mixed(e, e, a, b, p-q)
                if e == 0:
                    aux[symmetric('H', a, b)] -= p+q
                else:
                    aux[symmetric('G', a, b)] += p+q
                    if a == b:
                        aux[P(1, a)] -= p+q

    # Keep both orientations in the shared (1,0) block.
    G = mats[5]
    n = len(names(1, 0))
    m = n+15
    assert len(G) == m+13
    main_block(G, 1, 0)
    cross_block(G, 1, 0, 0, n)
    cross_block(G, 0, 1, 0, m)
    for a, b in product(support(0), repeat=2):
        aux[symmetric('H', a, b)] += G[n+a][n+b]
        if a == b:
            aux[P(0, a)] -= G[n+a][n+b]
    for a, b in product(support(1), repeat=2):
        aux[symmetric('G', a, b)] -= G[m+a-1][m+b-1]
    for a, b in product(support(0), support(1)):
        mixed(1, 0, a, b, -2*G[n+a][m+b-1])


def check():
    data, b, d = read()
    print('positive definite matrices:', sum(map(len, (data['one'], data['two'], data['extra']))))
    objective(b, d)
    base = linear(data['lp'])
    one_pool(data)
    print('row variables:', len(coef))
    prices = iter(data['match'])
    square_two(data, prices)
    row_moments(prices)
    change_center(data)
    profiles(prices)
    squares_exchange(data['extra'])
    beta_columns(data['beta'])

    # Each group has nonnegative coordinates of total mass at most one.
    worst = defaultdict(int)
    for key, value in coef.items():
        size = {'h': 1, 'W': 1, 'U': 1, 'R': 2, 'K': 3}[key[0]]
        group = key[:size]
        worst[group] = max(worst[group], -value.lo)
    # N uses the sum of two bidegrees when they are different.
    err = defaultdict(int)
    for key, value in aux.items():
        group = key[0]
        if isinstance(group, tuple):
            assert group[0] == 'N'
            err['N'] += value.bound()*mult(*group[1:])
        else:
            assert group in ('V', 'P', 'H', 'G')
            err[group] += value.bound()
    def up(a):
        return (a*10**10+D-1)//D
    print('losses in units of 10^-10')
    print({k: up(v) for k, v in worst.items()})
    print({k: up(v) for k, v in err.items()})
    lower = base.lo-sum(worst.values())-sum(err.values())
    print('lower, rounded down in the same units:', lower*10**10//D)
    assert lower * 10**10 >= 2171597 * D
    assert lower > 3*D//10**6


if __name__ == '__main__':
    check()

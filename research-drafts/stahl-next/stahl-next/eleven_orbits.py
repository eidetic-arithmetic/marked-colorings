"""Certify the three-family case of the sharp eleven-point loss bound.

Run beside thirteen.py and wide_fourteen.py with NumPy and SciPy installed.
The union records are the two-family bounds from the opposite-shift checker.
SciPy proposes dual multipliers. Python integers verify the strict bounds.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod
from sys import argv

from scipy.optimize import linprog
from scipy.sparse import coo_matrix
from opposite_shifts import ELEVEN_RECORDS
from thirteen import K, force_points, two_point_shadow
from wide_fourteen import SLOPES

SCALE = 1_000_000


def certify(rows, columns, coefficients, right, cost, upper):
    """Lower bound in units of 1/SCALE, using a common elastic slack."""
    # Original feasible assignments extend with zero slack. The elastic
    # problem is always feasible and bounded, including for impossible shapes.
    row_count = len(right)
    column_count = len(cost)
    rows = rows + list(range(row_count))
    columns = columns + [column_count] * row_count
    coefficients = coefficients + [-1] * row_count
    cost = cost + [10_000]
    upper = upper + [1000]
    matrix = coo_matrix((coefficients, (rows, columns)),
                        shape=(row_count, column_count + 1)).tocsc()
    proposal = linprog(cost, A_ub=matrix, b_ub=right,
                       bounds=[(0, u) for u in upper], method='highs')
    assert proposal.success
    y = [min(0, round(SCALE * float(v))) for v in proposal.ineqlin.marginals]
    # For Ax <= b, y <= 0 gives y^T Ax >= y^T b. Bound the residual
    # (c-A^T y)^T x independently on each variable's interval [0, u].
    residual = [SCALE * v for v in cost]
    for i, j, entry in zip(rows, columns, coefficients):
        residual[j] -= y[i] * entry
    return (sum(a * b for a, b in zip(right, y))
            + sum(u * min(0, r) for u, r in zip(upper, residual)))


def union_bound(L):
    return max((u for ell, u in ELEVEN_RECORDS if ell <= L))


@cache
def diversity(L):
    f = 210 - L
    p = f - 126
    lower = 11 * 63 * (9 * f * f - 3 * 462 * f)
    return [g for g in range(8, 127)
            if K(g, 5, 4) <= L+g and 11*(f-g) >= 5*f
            and lower <= 462*(11*(f-g)-5*f)*(5*f-11*p)]


@cache
def mild_core(L, g, m):
    for miss in range(8):
        try:
            force_points(g, L, miss, m, 10, SLOPES)
        except AssertionError:
            continue
        return g - m * miss
    return 0


@cache
def spectral_core(L, g):
    f = 210 - L
    lower = 11 * 63 * (9 * f * f - 3 * 462 * f)
    p = f - 126
    M = f - g
    D = L + g
    assert M >= 90
    a = max([0] + [a for a in range(91) if lower > 462 * ((11 * a - 5 * f) * (5 * f - 11 * p) + 22 * (M - a) * (M - p))])
    A = [d for d in range(g + 1) if max(a + 1, 84 - D + max(K(d, 5, 4), g - d) + d) <= min(M, 84 - K(g - d, 4, 3) + d)]
    return min((r for d, b in product(A, repeat=2) if b <= d
                for r in range(max(0, d+b-g), min(56, b)+1)
                if two_point_shadow(g, d, b, r, 5) <= D), default=None)


@cache
def structure(L, g):
    """Core length, diversity, off-center outliers, and link outliers."""
    r0 = spectral_core(L, g) if g >= 35 else 0
    if r0 is None:
        return None
    r = max(r0, mild_core(L, g, 2))
    r3 = max(0, mild_core(L, g, 3)) if g <= 27 else 0
    if r3 > 0 and g - r3 <= 6 and (r < g or g - r3 <= 3):
        m = 3
        r = r3
    elif r >= g - 5:
        m = 2
    elif r3 >= g - 6:
        m = 3
        r = r3
    else:
        return (0, g, 0, 0)
    q = comb(10 - m, 4) - K(r, 5, 4)
    if r == g:
        q = min(q, comb(10 - m, 4) - g - L)
    if q < 0:
        return None
    return (m, g, g - r, q)


def family_modes(L, min_g):
    out = {0: [], 2: [], 3: []}
    for g in diversity(L):
        if g >= min_g:
            p = structure(L, g)
            if p is not None:
                out[p[0]].append(p)
    return [v for v in out.values() if v]


def group(L, shapes):
    m = shapes[0][0]
    gs = [q[1] for q in shapes]
    if m == 0:
        return (m, L, min(gs), max(gs), -1, -1)
    return (m, L, min(gs), max(gs), max((q[2] for q in shapes)), max((q[3] for q in shapes)))


@cache
def lower(t, a, b, L3):
    return solve(t, a, b, L3)


def check(Ls):
    cap = 99 + 2 * (57 - sum(Ls)) // 3
    gs = [462 - union_bound(sum(Ls) - L) - cap for L in Ls]
    X, Y = [family_modes(L, g) for L, g in zip(Ls[:2], gs[:2])]
    if not X or not Y or (not any((g >= gs[2] for g in diversity(Ls[2])))):
        return (0, 0)
    joint_calls = 0
    overlap = tuple((420 - Ls[i] - Ls[j] - union_bound(Ls[i] + Ls[j]) for i, j in combinations(range(3), 2)))

    def explore(t, x, y):
        nonlocal calls, joint_calls
        a, b = (group(Ls[0], x), group(Ls[1], y))
        if a[3] < 126 - cap and (not any((u[0] and u[2] for u, p in t))):
            return
        if b[3] < 126 - cap and (not any((u[0] and u[4] for u, p in t))):
            return
        opt = lower(t, a, b, Ls[2])
        calls += 1
        if opt > cap * SCALE:
            return
        if len(x) == len(y) == 1:
            joint_calls += 1
            assert solve_joint(t, (a, b), Ls[2], overlap) > cap * SCALE, (Ls, cap, t, a, b)
            return
        if len(x) >= len(y):
            q = len(x) // 2
            explore(t, x[:q], y)
            explore(t, x[q:], y)
        else:
            q = len(y) // 2
            explore(t, x, y[:q])
            explore(t, x, y[q:])
    calls = 0
    for x, y in product(X, Y):
        for t in configs(x[0][0], y[0][0]):
            explore(t, x, y)
    return (calls, joint_calls)


@cache
def orbits(cells):
    orbs = [tuple(x) for x in product(*(range(c + 1) for c in cells)) if sum(x) == 5]
    masses = [prod((comb(p, a) for a, p in zip(x, cells))) for x in orbs]
    edges = [(i, j) for i, x in enumerate(orbs) for j, y in enumerate(orbs[i:], i) if all((a + b <= c for a, b, c in zip(x, y, cells)))]
    assert sum(masses) == 462
    return orbs, masses, edges


@cache
def configs(m, n):
    """All placements up to permutations fixing the marked point."""
    seen = set()
    B = [sum((1 << i for i in s)) for s in combinations(range(11), n)]
    for ia in range(min(2, m + 1)):
        if not ia:
            a = ((1 << m) - 1) << 1
        else:
            a = (1 << m) - 1
        for x in [1 << i for i in range(11) if not a >> i & 1]:
            for b in B:
                for y in [1 << i for i in range(11) if not b >> i & 1]:
                    typ = Counter(((i == 0, bool(a >> i & 1), bool(x >> i & 1), bool(b >> i & 1), bool(y >> i & 1)) for i in range(11)))
                    t = tuple(sorted(typ.items()))
                    if t not in seen:
                        seen.add(t)
    return sorted(seen)


def solve(t, t1, t2, L3):
    """Marginals of all three classes, plus a loss at each orbit."""
    """Use each color's marginal membership across a site orbit."""
    typ, cells = zip(*t)
    orbs, masses, edges = orbits(cells)
    N = len(orbs)
    D = [1 + sum((xi for xi, u in zip(x, typ) if u[0])) for x in orbs]
    bounds = [(0, 1) for _ in range(3 * N)] + [(0, 2) for _ in range(N)]
    I = []
    J = []
    E = []
    b = []

    def add(items, r):
        for i, v in items:
            I.append(len(b))
            J.append(i)
            E.append(v)
        b.append(r)
    for i, d in enumerate(D):
        add([(j * N + i, -1) for j in range(4)], -d)
    for j in range(3):
        for i, k in edges:
            add([(j * N + i, 1), (j * N + k, 1)], 1)
    for j, shape in enumerate([t1, t2]):
        m, L, lo, hi, p, q = shape
        off = []
        bad = []
        missing = []
        for i, x in enumerate(orbs):
            a0 = sum((xi for xi, u in zip(x, typ) if u[1 + j * 2]))
            x0 = any((xi and u[2 + j * 2] for xi, u in zip(x, typ)))
            if not x0:
                off.append(i)
                if a0 < m:
                    bad.append(i)
            elif a0 == 0:
                missing.append(i)
        add([(j * N + i, -p0) for i, p0 in enumerate(masses)], L - 210)
        if lo >= 0:
            add([(j * N + i, masses[i]) for i in off], hi)
            add([(j * N + i, -masses[i]) for i in off], -lo)
        if p >= 0:
            add([(j * N + i, masses[i]) for i in bad], p)
        if q >= 0:
            add([(j * N + i, masses[i]) for i in missing], q)
    add([(2 * N + i, -p0) for i, p0 in enumerate(masses)], L3 - 210)
    return certify(I, J, E, b, [0] * (3 * N) + masses, [up for _, up in bounds])


def solve_joint(t, shapes, L3, overlap):
    """The eight joint membership frequencies at every orbit."""
    """Use all eight joint membership patterns across each site orbit."""
    typ, cells = zip(*t)
    orbs, masses, edges = orbits(cells)
    N = len(orbs)
    demands = [1 + sum((a for a, u in zip(x, typ) if u[0])) for x in orbs]
    row_numbers, column_numbers, coefficients, rhs = ([], [], [], [])

    def add(items, bound):
        for column, coefficient in items:
            if coefficient:
                row_numbers.append(len(rhs))
                column_numbers.append(column)
                coefficients.append(coefficient)
        rhs.append(bound)

    def color(site, mask, weight=1):
        return [(8 * site + s, weight) for s in range(8) if s & mask == mask]
    for i in range(N):
        add(color(i, 0), 1)
        add(color(i, 0, -1), -1)
    for i, j in edges:
        for c in (1, 2, 4):
            add(color(i, c) + color(j, c), 1)
    for c, bound in zip((3, 5, 6), overlap):
        add([term for i, mass in enumerate(masses) for term in color(i, c, -mass)], -bound)
    for l, L in enumerate([s[1] for s in shapes] + [L3]):
        c = 1 << l
        total = [term for i, mass in enumerate(masses) for term in color(i, c, mass)]
        add(total, 210 - L)
        add([(i, -v) for i, v in total], L - 210)
        if l < 2:
            m, L, lo, hi, p, q = shapes[l]
            j = next((j for j, u in enumerate(typ) if u[2 + 2 * l]))
            core = [j for j, u in enumerate(typ) if u[1 + 2 * l]]
            off, outside_core, link_outliers = ([], [], [])
            for i, x in enumerate(orbs):
                meets_core = sum((x[k] for k in core))
                mass = masses[i]
                if not x[j]:
                    off.extend(color(i, c, mass))
                    if meets_core < m:
                        outside_core.extend(color(i, c, mass))
                elif not meets_core:
                    link_outliers.extend(color(i, c, mass))
            add(off, hi)
            add([(i, -v) for i, v in off], -lo)
            if p >= 0:
                add(outside_core, p)
            if q >= 0:
                add(link_outliers, q)
        for k, size in enumerate(cells):
            degree = [term for i, (x, mass) in enumerate(zip(orbs, masses)) for term in color(i, c, mass * x[k] // size)]
            add([(i, -v) for i, v in degree], L - 84)
            if l < 2 and k != j:
                center = [term for i, (x, mass) in enumerate(zip(orbs, masses)) if x[j] for term in color(i, c, -mass)]
                add(degree + center, 0)
    cost = [mass * max(demand - p.bit_count(), 0) for demand, mass in zip(demands, masses) for p in range(8)]
    return certify(row_numbers, column_numbers, coefficients, rhs, cost, [1] * len(cost))


def main():
    if not __debug__:
        raise RuntimeError("Assertions required to verify the certificates")
    profiles = [charges for charges in combinations_with_replacement(range(14, 30), 3) if sum(charges) <= 57]
    workers = int(argv[1]) if len(argv) > 1 else 1
    with ProcessPoolExecutor(max_workers=workers) as pool:
        results = list(pool.map(check, profiles))
    separate, joint = map(sum, zip(*results))
    assert len(profiles) == 174
    print(f'{len(profiles)} charge triples, {separate} marginal tests and {joint} joint tests')


if __name__ == '__main__':
    main()

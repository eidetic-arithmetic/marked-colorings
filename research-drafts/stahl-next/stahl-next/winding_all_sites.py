"""Exact all-site certificate for the first winding jump. No solver needed."""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

from winding_obstructions import matrices, verify_torus


def indices(mask):
    while mask:
        p = mask & -mask
        yield p.bit_length() - 1
        mask ^= p


def geometry(H, full):
    n = len(H)
    V = H + [full ^ x for x in H]
    m = full.bit_count() // 2
    assert len(set(V)) == 2 * n and all(x.bit_count() == m for x in V)
    D = [[(x ^ y).bit_count() // 2 for y in V] for x in V]
    # Price via paths using only the displayed sets and their complements.
    inf = 2 * m + 1
    P = [
        [int(i // n != j // n) if d <= 1 else inf for j, d in enumerate(row)]
        for i, row in enumerate(D)
    ]
    adjacent = [[h for h, d in enumerate(row) if d == 1] for row in D]
    for d in range(2, m + 1):
        for i in range(2 * n):
            for j in range(2 * n):
                if D[i][j] == d:
                    P[i][j] = min(
                        [inf]
                        + [P[i][h] + P[h][j] for h in adjacent[i] if D[h][j] == d - 1]
                    )
    return V, D, P


def patterns(D, P):
    """Enumerate every bit pattern obeying the tight triangle comparisons."""
    n = len(D) // 2

    def opp(j):
        return (j + n) % (2 * n)

    # The three indicated literals cannot have the same truth value.
    clauses = set()
    for i in range(n):
        for j in range(2 * n):
            if P[i][j] + P[i][opp(j)] != 3:
                continue
            for h in range(2 * n):
                if (
                    D[i][h] + D[h][j] == D[i][j]
                    and P[i][h] + P[h][j] == P[i][j]
                    and len({i, j % n, h % n}) == 3
                ):
                    t = tuple(sorted((i, opp(h), j)))
                    clauses.add(min(t, tuple(sorted(opp(x) for x in t))))

    indexed = [[] for _ in range(2 * n)]
    for t in clauses:
        for a, b, c in ((t[0], t[1], t[2]), (t[1], t[2], t[0]), (t[2], t[0], t[1])):
            indexed[a].append((b, c))
            indexed[opp(a)].append((opp(b), opp(c)))
    order = sorted(range(n), key=lambda i: -len(indexed[i]))

    def visit(marked, stack):
        while stack:
            a = stack.pop()
            if marked >> a & 1:
                continue
            if marked >> opp(a) & 1:
                return
            marked |= 1 << a
            for b, c in indexed[a]:
                if marked >> b & 1:
                    stack.append(opp(c))
                if marked >> c & 1:
                    stack.append(opp(b))
        assigned = marked | (marked >> n)
        for i in order:
            if not assigned >> i & 1:
                yield from visit(marked, [i])
                yield from visit(marked, [opp(i)])
                return
        yield marked

    return len(clauses), visit(0, [])


def forced_faces(V, D, P):
    n = len(V) // 2
    out = []
    for i in range(n):
        for j in range(2 * n):
            if D[i][j] != 1 or P[i][j] + P[i][(j + n) % (2 * n)] != 3:
                continue
            out.append((V[i] & V[j], i, j))
            if j >= n:
                out.append((V[i + n] & V[j - n], i + n, j - n))
    return out


def independence(weights):
    W = sorted(weights)
    adj = [sum(1 << j for j, y in enumerate(W) if not x & y) for x in W]

    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        component = front = mask & -mask
        while front:
            p = front & -front
            front ^= p
            new = adj[p.bit_length() - 1] & mask & ~component
            component |= new
            front |= new
        if component != mask:
            return alpha(component) + alpha(mask ^ component)
        i = max(indices(mask), key=lambda j: (adj[j] & mask).bit_count())
        rest = mask ^ (1 << i)
        return max(alpha(rest), weights[W[i]] + alpha(rest & ~adj[i]))

    return W, alpha


def check():
    root = Path(__file__).parent
    r = json.loads((root / "winding_obstructions.json").read_text())[0]
    cert = json.loads((root / "winding_strict_9.json").read_text())
    a, b = r["a"], r["b"]
    k = a + b
    m = k + 1
    full = (1 << (2 * m)) - 1
    orders = matrices(a, b, r["transfer"])
    high = {}
    assert verify_torus(*next(orders), r["first"], high) == (0, 1)
    assert verify_torus(*next(orders), r["second"], high) == (1, 0)
    H = list(high.values())
    n = len(H)
    assert (k, n) == (9, 57)
    V, D, P = geometry(H, full)
    clauses, assignments = patterns(D, P)
    forced = forced_faces(V, D, P)
    weights = {int(x): w for x, w in cert["sites"].items()}
    assert all(
        0 < x < full and x.bit_count() == k and isinstance(w, int) and w > 0
        for x, w in weights.items()
    )
    W, alpha = independence(weights)
    lam = cert["multiplier"]
    assert isinstance(lam, int) and lam > 0
    M = lam * sum(weights.values())
    slope = const = 0
    for i, w in cert["high"]:
        assert 0 <= i < n and isinstance(w, int) and w > 0
        slope += m * w
        const += w
    for i, j, w in cert["differences"]:
        assert 0 <= i < n and 0 <= j < n and i != j and isinstance(w, int) and w > 0
        assert P[i][j] <= D[i][j]
        slope += 2 * D[i][j] * w
        const += P[i][j] * w
    assert slope == k * M and const < M

    counts = Counter()
    for f in assignments:
        counts["patterns"] += 1
        rows = {}
        for x, i, j in forced:
            yes = (f >> i & 1) and (f >> j & 1)
            if rows.setdefault(x, yes) != yes:
                break
        else:
            counts["consistent"] += 1
            used = [x for x in rows if rows[x]] + [H[i] for i in range(n) if f >> i & 1]
            absent = [H[i] for i in range(n) if not f >> i & 1]
            # No used face can lie in an absent high. All used rows must intersect.
            if any(not x & y for x, y in combinations(used, 2)):
                continue
            if any(x & y == x for x in used for y in absent):
                continue
            counts["valid"] += 1
            eligible = sum(
                1 << t
                for t, x in enumerate(W)
                if rows.get(x, 1)
                and all(x & y for y in used)
                and all(x & y != x for y in absent)
            )
            price = sum(w for i, w in cert["high"] if f >> i & 1)
            price += sum(w for i, j, w in cert["differences"] if (f >> i ^ f >> j) & 1)
            assert lam * alpha(eligible) <= price, (f, price, alpha(eligible))
            if lam * alpha(eligible) == price:
                counts["tight"] += 1
    print("clauses", clauses, "forced faces", len(set(x for x, _, _ in forced)))
    print(dict(counts))
    print(
        "weighted sites",
        len(W),
        "unexposed",
        sum(all(x & h != x for h in H) for x in W),
    )
    print("comparison upper", slope, const, "demand lower", k * M, M, "gap", M - const)


if __name__ == "__main__":
    check()

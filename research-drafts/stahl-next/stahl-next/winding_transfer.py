"""Integer verification for the pair transfer using critical paths alone."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from winding_all_sites import forced_faces, geometry
from winding_obstructions import matrices, verify_torus


def restrictions(V, D, P):
    n = len(V) // 2

    def opp(x):
        return (x + n) % (2 * n)

    vertices = set()
    clauses = set()
    equality = {}

    def forbid(*positions):
        t = set(positions)
        if not any(opp(i) in t for i in t):
            clauses.add(tuple(sorted(t)))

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
                    vertices.update((i, j % n, h % n))
                    forbid(i, opp(h), j)
                    forbid(opp(i), h, opp(j))

    for i in vertices:
        for j in range(2 * n):
            if j % n not in vertices or D[i][j] != 1 or P[i][j] + P[i][opp(j)] != 3:
                continue
            equality.setdefault(V[i] & V[j], set()).add(tuple(sorted((i, j))))
            if j >= n:
                equality.setdefault(V[opp(i)] & V[opp(j)], set()).add(
                    tuple(sorted((opp(i), opp(j))))
                )
    for x, pairs in equality.items():
        for p in pairs:
            for i in vertices:
                if x & V[i] == x:
                    forbid(*p, opp(i))
                if not x & V[i]:
                    forbid(*p, i)
            for q in pairs:
                for z in q:
                    forbid(*p, opp(z))
    for x, y in combinations(equality, 2):
        if not x & y:
            forbid(*min(equality[x]), *min(equality[y]))
    return vertices, clauses, len(equality)


def enumerate_bits(n, vertices, clauses):
    def opp(j):
        return (j + n) % (2 * n)

    triple = [[0] * (2 * n) for _ in range(2 * n)]
    other = [[] for _ in range(2 * n)]
    degree = Counter()
    for c in clauses:
        assert len(c) in (3, 4)
        for a in c:
            degree[a % n] += 1
            if len(c) == 3:
                b, d = (j for j in c if j != a)
                triple[a][b] |= 1 << opp(d)
                triple[a][d] |= 1 << opp(b)
            else:
                other[a].append(tuple(j for j in c if j != a))
    order = sorted(vertices, key=lambda j: -degree[j])

    def visit(marked, unmarked, active, todo):
        while todo:
            b = todo & -todo
            todo ^= b
            if b & unmarked:
                return
            if b & marked:
                continue
            a = b.bit_length() - 1
            implied = 0
            row = triple[a]
            for y in active:
                implied |= row[y]
            for u, v, w in other[a]:
                if marked >> u & 1:
                    if marked >> v & 1:
                        implied |= 1 << opp(w)
                    if marked >> w & 1:
                        implied |= 1 << opp(v)
                elif marked >> v & 1 and marked >> w & 1:
                    implied |= 1 << opp(u)
            marked |= b
            unmarked |= 1 << opp(a)
            if implied & unmarked:
                return
            active.append(a)
            todo = (todo | implied) & ~marked

        decided = marked | unmarked
        for i in order:
            if not decided >> i & 1:
                yield from visit(marked, unmarked, active.copy(), 1 << i)
                yield from visit(marked, unmarked, active.copy(), 1 << opp(i))
                return
        yield marked

    return visit(0, 0, [], 0)


def check():
    root = Path(__file__).parent
    r = json.loads((root / "winding_obstructions.json").read_text())[1]
    coeff = json.loads((root / "winding_identity_15.json").read_text())
    a, b = r["a"], r["b"]
    m = a + b + 1
    orders = matrices(a, b, r["transfer"])
    high = {}
    assert verify_torus(*next(orders), r["first"], high) == (0, 1)
    assert verify_torus(*next(orders), r["second"], high) == (1, 0)
    H = list(high.values())
    n = len(H)
    assert (m, n) == (16, 165)
    V, D, P = geometry(H, (1 << (2 * m)) - 1)
    vertices, clauses, faces = restrictions(V, D, P)
    print("vertices", len(vertices), "clauses", len(clauses), "forced faces", faces)
    assert coeff[0] == ["total", 3]
    slope, constant = 6 * m, 9
    for name, i, j, c in coeff[1:]:
        assert name == "distance" and isinstance(c, int)
        assert 0 <= i < n and 0 <= j < 2 * n
        assert i in vertices and j % n in vertices
        assert D[i][j] == 1 and P[i][j] + P[i][(j + n) % (2 * n)] == 3
        slope += 2 * c
        constant += c * P[i][j]

    # Each of the 165 highs can have a name on all of its facets if
    # considered separately. Check the necessary pairwise intersections
    # with every used literal and every forced site. Any unspecified
    # literal can then be read off a maximal intersecting extension.
    forced = forced_faces(V, D, P)
    assert all(i % n in vertices and j % n in vertices for _, i, j in forced)
    candidates = set(H)
    total = 0
    for f in enumerate_bits(n, vertices, clauses):
        if candidates:
            used = {x for i, x in enumerate(V) if f >> i & 1}
            used.update(x for x, i, j in forced if f >> i & 1 and f >> j & 1)
            possible = {
                h for h in candidates if all((h & x).bit_count() >= 2 for x in used)
            }
            if possible:
                assert all(x & y for x, y in combinations(used, 2))
                for x, i, j in forced:
                    if x not in used:
                        assert any(not x & y for y in used)
                candidates -= possible
        value = 3 + sum(c for _, i, j, c in coeff[1:] if (f >> i ^ f >> j) & 1)
        assert value == 0
        total += 1
    assert slope == 0 and constant == -46
    assert not candidates
    print("patterns", total, "slope", slope, "constant", constant)
    print("individually possible common names", len(H))


if __name__ == "__main__":
    check()

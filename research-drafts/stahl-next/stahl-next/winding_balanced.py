"""Reconstruct the balanced graphs, including witnessing circuits and point columns."""

import json
from collections import Counter
from functools import lru_cache
from itertools import combinations
from pathlib import Path

import winding_all_sites
import winding_transfer
from winding_obstructions import matrices, verify_torus

ROOT = Path(__file__).parent


def build(index):
    record = json.loads((ROOT / "winding_obstructions.json").read_text())[index]
    a, b = record["a"], record["b"]
    m = a + b + 1
    full = (1 << (2 * m)) - 1
    highs = {}
    orders = matrices(a, b, record["transfer"])
    for name in ("first", "second"):
        verify_torus(*next(orders), record[name], highs)
    H = list(highs.values())
    n = len(H)
    V, D, P = winding_all_sites.geometry(H, full)

    def opp(i):
        return (i + n) % (2 * n)

    @lru_cache(None)
    def path(i, j):
        if i == j:
            return (i,)
        assert P[i][j] <= D[i][j]
        v = next(
            t
            for t in range(2 * n)
            if D[i][t] == 1 and D[t][j] + 1 == D[i][j] and P[i][t] + P[t][j] == P[i][j]
        )
        return (i,) + path(v, j)

    def key(*literals):
        # An edge or a forbidden monochromatic triple, up to negation.
        return min(tuple(sorted(literals)), tuple(sorted(opp(t) for t in literals)))

    covered = set()
    circuits = []

    def cover(i, h, j):
        walk = path(i, h)[:-1] + path(h, j)[:-1] + path(j, opp(i))
        assert len(walk) == m + 1 and walk[0] == opp(walk[-1])
        assert all(D[x][y] == 1 for x, y in zip(walk, walk[1:]))
        assert sum(P[x][y] for x, y in zip(walk, walk[1:])) == 3
        circuits.append(walk)
        covered.update(key(x, y) for x, y in zip(walk, walk[1:]))
        # A single bit change cannot give equal bits at x and z and
        # the opposite bit at y. The last vertex is opposite the first.
        covered.update(key(x, opp(y), z) for x, y, z in combinations(walk[:-1], 3))

    for i in range(n):
        for j in range(2 * n):
            assert P[i][j] + P[i][opp(j)] >= 3
            if P[i][j] + P[i][opp(j)] > 3:
                continue
            for h in range(2 * n):
                if D[i][h] + D[h][j] != D[i][j] or P[i][h] + P[h][j] != P[i][j]:
                    continue
                if len({i, h % n, j % n}) < 3:
                    continue
                test = key(i, opp(h), j)
                if test not in covered:
                    cover(i, h, j)
                assert test in covered
    for i in range(n):
        for j in range(2 * n):
            if D[i][j] == 1 and P[i][j] + P[i][opp(j)] == 3:
                if key(i, j) not in covered:
                    cover(i, i, j)
                assert key(i, j) in covered

    rows = Counter()

    def step(x, y, c):
        assert D[x][y] == 1
        u, v = H[x % n], H[y % n]
        if x // n == y // n:
            rows[full ^ u] += c
            rows[full ^ v] += c
            rows[u & v] += 2 * c
            return 2 * c
        rows[u & ~v] += c
        rows[v & ~u] += c
        return c

    def addpath(walk, c):
        return sum(step(x, y, c) for x, y in zip(walk, walk[1:]))

    if index == 0:
        cert = json.loads((ROOT / "winding_strict_9.json").read_text())
        constant = 0
        for mask, w in cert["sites"].items():
            rows[int(mask)] += cert["multiplier"] * w
        penalty = sum(rows.values())
        for i, u in cert["high"]:
            rows[full ^ H[i]] += u
            constant += u
        for i, j, v in cert["differences"]:
            constant += addpath(path(i, j), v)
        base_defect, gap = 1538, 32
    else:
        cert = json.loads((ROOT / "winding_identity_15.json").read_text())
        constant = cert[0][1]
        penalty = 0
        for _, i, j, c in cert[1:]:
            assert key(i, j) in covered
            constant += step(i, j, c)
            penalty += 2 * abs(c)
        base_defect, gap = -6, 46
    assert sum(rows.values()) - 2 * constant == base_defect
    for walk in circuits:
        constant += addpath(walk, penalty) - penalty
    assert min(rows.values()) >= 0
    assert all(x.bit_count() == m - 1 or full ^ x in H for x in rows)
    size = sum(rows.values())
    defect = size - 2 * constant
    assert defect == base_defect + 2 * penalty * len(circuits) > 0
    assert constant - (m - 2) * defect == gap
    for t in range(2 * m):
        assert sum(b for x, b in rows.items() if x >> t & 1) == constant
    support = sum(b > 0 for b in rows.values())
    print(
        "rank",
        m - 1,
        "circuits",
        len(circuits),
        "support",
        support,
        "rows",
        size,
        "load",
        constant,
        "defect",
        defect,
        "gap",
        gap,
    )
    return +rows


if __name__ == "__main__":
    winding_all_sites.check()
    winding_transfer.check()
    for index in (0, 1):
        build(index)

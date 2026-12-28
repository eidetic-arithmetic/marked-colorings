"""Exact price on the 57 high rows and their 481 faces."""

import json
from itertools import combinations
from pathlib import Path

from winding_obstructions import matrices, verify_torus


def check():
    r = json.loads(Path(__file__).with_name("winding_obstructions.json").read_text())[0]
    a, b = r["a"], r["b"]
    n = 2 * (a + b + 1)
    k = a + b
    full = (1 << n) - 1
    orders = matrices(a, b, r["transfer"])
    high = {}
    assert verify_torus(*next(orders), r["first"], high) == (0, 1)
    assert verify_torus(*next(orders), r["second"], high) == (1, 0)
    H = list(high.values())
    chosen = json.loads(Path(__file__).with_name("winding_special_9.json").read_text())[
        0
    ]
    pivot = 1 << chosen["pivot"]
    L = {int(x): v for x, v in chosen["labels"].items()}
    Z = {int(x): v for x, v in chosen["deleted"].items()}
    assert set(L) == set(H) and pivot == 4
    assert set(Z) == {v ^ pivot for v in H if v & pivot}
    palette = (1 << (n + 4)) - 1 - pivot
    sites = {}
    for v in H:
        assert 0 < L[v] < 16 and L[v].bit_count() == 1 + bool(v & pivot)
        for i in range(n):
            p = 1 << i
            if not v & p:
                continue
            s = v ^ p
            f = Z[s] if p == pivot else L[v]
            assert 0 < f < 16 and f.bit_count() == 1 + bool(s & pivot)
            assert f & L[v] == f
            colors = (s & ~pivot) | (f << n)
            assert sites.setdefault(s, colors) == colors
            assert colors.bit_count() == k + 1
    assert palette.bit_count() == n + 3
    for s, t in combinations(sites, 2):
        if not s & t:
            assert not (sites[s] & sites[t])
    for v in H:
        union = 0
        for s in sites:
            if s & v == s:
                union |= sites[s]
        assert union == (v & ~pivot) | (L[v] << n)
        assert union.bit_count() == k + 2
    print(
        "intersecting names",
        palette.bit_count(),
        "site load",
        k + 1,
        "number",
        len(sites),
        "high union",
        k + 2,
        "number",
        len(H),
    )
    # The other direction is a projective 10-cycle of cost three.
    cycle = [7, 8, 9, 10, 11, 12, 29, 30, 31, 32]
    losses = [0] * n
    far = 0
    for i, j in zip(cycle, cycle[1:] + cycle[:1]):
        x, y = H[i], H[j]
        b = int((x & y).bit_count() == 1)
        if b:
            y ^= full
            far += 1
        assert (x ^ y).bit_count() == 2
        for q in range(n):
            losses[q] += ((x ^ y) >> q) & 1
    assert far == 3 and losses == [1] * n
    print("signed cycle", len(cycle), "cost", far, "point loads", set(losses))


if __name__ == "__main__":
    check()

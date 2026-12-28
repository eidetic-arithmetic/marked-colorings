"""Verify strict shadow witnesses by exact integer arithmetic."""

import json
from pathlib import Path

from winding_obstructions import matrices, verify_torus


def verify_shadow(record):
    a, b = record["a"], record["b"]
    k = a + b
    n = 2 * k + 2
    choices = matrices(a, b, record["transfer"])
    high = {}
    w1 = verify_torus(*next(choices), record["first"], high)
    w2 = verify_torus(*next(choices), record["second"], high)
    assert w1 == (0, 1) and w2 == (1, 0)
    H = list(high.values())
    # Order the exposed sites by first appearance, deleting points in ascending order.
    U = {}
    for v in H:
        for i in range(n):
            if v >> i & 1:
                U.setdefault(v ^ (1 << i), []).append(v)
    S = list(U)
    witness = json.loads(
        Path(__file__).with_name(f"winding_prices_{k}.json").read_text()
    )
    src = iter(witness["delta"])
    delta = {(v, i): next(src) for v in H for i in range(n) if v >> i & 1}
    assert next(src, None) is None
    assert all(isinstance(d, int) for d in delta.values())
    neg = {v: sum(delta[v, i] for i in range(n) if v >> i & 1) for v in H}
    pos = {
        x: sum(min(delta[v, i] for v in U[x]) for i in range(n) if x >> i & 1)
        for x in S
    }
    centers = [0] * n
    for i, t, z in witness["exceptions"]:
        assert 0 <= i < n and 0 <= t < len(S) and isinstance(z, int) and z > 0
        x = S[t]
        assert not x >> i & 1
        centers[i] += z
        pos[x] += z
        for y in S:
            if y >> i & 1 and not (x & y):
                pos[y] -= z
        for v in U[x]:
            if not v >> i & 1:
                neg[v] += z
    assert min(pos.values()) >= 1
    assert max(neg.values()) <= -1
    scale = max(centers) + max(map(abs, delta.values())) + 1
    print(
        k,
        len(H),
        len(S),
        len(witness["exceptions"]),
        scale,
        min(pos.values()),
        max(neg.values()),
    )


if __name__ == "__main__":
    records = json.loads(
        Path(__file__).with_name("winding_obstructions.json").read_text()
    )
    for record in records[:2]:
        verify_shadow(record)

"""Integer verifier for two odd-block tori. No solver or third-party package."""

import json
from fractions import Fraction
from pathlib import Path


def matrices(a, b, transfer):
    r = 2 * a + 1
    s = 2 * b + 1
    x = list(range(r))
    y = list(range(r, r + s))
    yield x, y
    if transfer:
        yield [y[0]] + x[:a] + [y[b]] + x[a:], [v for v in y if v not in (y[0], y[b])]
    else:
        yield x, [y[1], y[0]] + y[2:]


def verify_torus(x, y, matrix, high):
    """Read row-major bits, one for a horizontal pair and zero for a vertical."""
    r, s = len(x), len(y)
    a, b = r // 2, s // 2
    assert r == 2 * a + 1 and s == 2 * b + 1
    assert sorted(x + y) == list(range(r + s))
    assert 0 <= matrix < 1 << (r * s)
    full = (1 << (r + s)) - 1
    xmask = sum(1 << v for v in x)
    edges = {(i, j): [] for i in range(r) for j in range(s)}
    for i in range(r):
        for j in range(s):
            t = sum(1 << x[(i + z) % r] for z in range(a))
            u = sum(1 << y[(j + z) % s] for z in range(b))
            if matrix >> (i * s + j) & 1:
                m = (xmask ^ t) | u
                p, q, dx, dy = (i + a) % r, j, 1, 0
            else:
                m = full ^ ((xmask ^ t) | u)
                p, q, dx, dy = i, (j + b) % s, 0, 1
            assert m.bit_count() == a + b + 1
            key = min(m, full ^ m)
            assert high.setdefault(key, m) == m
            after = (p + dx) % r, (q + dy) % s
            edges[p, q].append((after, dx, dy))
            edges[after].append(((p, q), -dx, -dy))

    # Lift spanning forests. All differences on closing edges are windings.
    seen, winds = {}, set()
    for start in edges:
        if start in seen:
            continue
        seen[start] = (0, 0)
        queue = [start]
        for v in queue:
            vx, vy = seen[v]
            for w, dx, dy in edges[v]:
                X, Y = vx + dx, vy + dy
                if w not in seen:
                    seen[w] = (X, Y)
                    queue.append(w)
                px, py = seen[w]
                assert (X - px) % r == (Y - py) % s == 0
                i, j = (X - px) // r, (Y - py) // s
                if i < 0 or i == 0 and j < 0:
                    i, j = -i, -j
                if (i, j) != (0, 0):
                    winds.add((i, j))
    assert len(winds) == 1
    return next(iter(winds))


def verify_metric(high, k, coefficients):
    n = 2 * k + 2
    m = k + 1
    adj = {u: {v for v in high if (u ^ v).bit_count() == 2} for u in high}
    # The cut library starts with the point stars, followed by all balls.
    cuts = [{v for v in high if v >> i & 1} for i in range(n)]
    for v in high:
        ball = {v}
        front = {v}
        while front:
            cuts.append(ball)
            front = set.union(*(adj[w] for w in front)) - ball
            ball = ball | front
    assert all(
        0 <= i < len(cuts) and c > 0 and isinstance(c, int) for i, c in coefficients
    )
    near, far = [], []
    for i, u in enumerate(high):
        for v in high[:i]:
            j = (u & v).bit_count()
            if j != k and j > 2:
                continue
            d = sum(c for q, c in coefficients if (v in cuts[q]) != (u in cuts[q]))
            if j == k:
                near.append(d)
            if j <= 2:
                far.append(Fraction(d, m - j))
    assert max(near) < min(far)
    return len(near), len(far), max(near), min(far)


def verify(record):
    a, b = record["a"], record["b"]
    choices = matrices(a, b, record["transfer"])
    high = {}
    old = verify_torus(*next(choices), record["first"], high)
    new = verify_torus(*next(choices), record["second"], high)
    assert old[0] % 2 != new[0] % 2
    near, far, U, L = verify_metric(list(high.values()), a + b, record["cuts"])
    print(
        a,
        b,
        "transfer" if record["transfer"] else "swap",
        old,
        new,
        len(high),
        near,
        far,
        U,
        L,
    )


if __name__ == "__main__":
    for record in json.loads(Path(__file__).with_suffix(".json").read_text()):
        verify(record)

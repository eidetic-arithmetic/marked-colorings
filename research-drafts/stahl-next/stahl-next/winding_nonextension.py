import json
from functools import lru_cache
from pathlib import Path


def bits(x):
    while x:
        p = x & -x
        yield p
        x ^= p


def bound(H, weights):
    rows = sorted(weights)
    neigh = [sum(1 << j for j, y in enumerate(rows) if not x & y) for x in rows]
    needs = [sum(1 << j for j, y in enumerate(H) if x & y == x) for x in rows]
    miss = [sum(1 << j for j, y in enumerate(H) if not x & y) for x in rows]

    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        first = mask & -mask
        reach = front = first
        while front:
            x = front & -front
            front ^= x
            add = neigh[x.bit_length() - 1] & mask & ~reach
            reach |= add
            front |= add
        if reach != mask:
            return alpha(reach) + alpha(mask ^ reach)
        i = max(
            (p.bit_length() - 1 for p in bits(mask)),
            key=lambda i: (neigh[i] & mask).bit_count(),
        )
        remain = mask ^ (1 << i)
        return max(alpha(remain), weights[rows[i]] + alpha(remain & ~neigh[i]))

    def price(sign):
        a = sum(
            1 << i
            for i, x in enumerate(rows)
            if not needs[i] & ~sign and not miss[i] & sign
        )
        return alpha(a)

    return price


def check():
    here = Path(__file__).parent
    W = {
        int(x): v
        for x, v in json.loads((here / "winding_weights_9.json").read_text()).items()
    }
    data = json.loads((here / "winding_special_9.json").read_text())[0]
    F = {int(x): a for x, a in data["labels"].items()}
    H = list(F)
    assert len(H) == 57 and data["pivot"] == 2
    assert len(W) == 57 and sum(W.values()) == 105
    assert all(
        x.bit_count() == 9 and 0 < x < (1 << 20) and isinstance(v, int) and v > 0
        for x, v in W.items()
    )
    assert sum(any(x & h == x for h in H) for x in W) == 27
    price = bound(H, W)
    stars = [
        price(sum(1 << i for i, h in enumerate(H) if h >> q & 1)) for q in range(20)
    ]
    labels = [
        price(sum(1 << i for i, h in enumerate(H) if F[h] >> j & 1)) for j in range(4)
    ]
    assert stars == [sum(v for x, v in W.items() if x >> q & 1) for q in range(20)]
    assert stars[2] == 50 and sum(stars) == 945
    assert labels == [35, 42, 28, 49]
    print(
        "sites",
        len(W),
        "total",
        sum(W.values()),
        "point 2",
        stars[2],
        "special",
        labels,
    )
    print("deficiency", sum(W.values()) + stars[2] - sum(labels))


if __name__ == "__main__":
    check()

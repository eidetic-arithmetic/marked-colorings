"""Count core profiles in Three-Anchors-Five.md."""

from math import comb


def choose(n, k):
    return comb(n, k) if n >= k else 0


def profiles(d):
    # (u,h,s,t,q,w,z) as in the paper.  Only z has zero cost.
    def generate(costs, budget, left):
        if not costs:
            yield (left,)
            return
        for count in range(min(budget // costs[0], left) + 1):
            for tail in generate(
                costs[1:], budget - costs[0] * count, left - count
            ):
                yield (count,) + tail

    for profile in generate((5, 5, 4, 3, 2, 1), d + 5 if d > 10 else 5, d + 1):
        u, h, s, t, q, w, z = profile
        e = 5 * (u + h) + 4 * s + 3 * t + 2 * q + w
        extra = 25 * h + 16 * s + 9 * t + 4 * q + w
        if (d - 1) * (d + 5 - e) + extra < 10 * z + 6 * w + 3 * q + t:
            continue

        incidences = 4 * max(0, e - 5)
        shared = 0
        for i in range(1, 6):
            incidences = max(0, incidences - sum(profile[1 + i :]))
            shared += incidences
        if shared > extra:
            continue

        m = d - 5 * u - 2 * h
        for j in range(1, 6):
            capacity = sum(
                profile[1 + k] * choose(m - k, 5 - k) for k in range(j, 6)
            )
            if capacity < choose(m, 5):
                break
            m -= profile[1 + j]
        else:
            yield profile


if __name__ == "__main__":
    remaining = [(d, c) for d in range(9, 30) for c in profiles(d)]
    assert remaining == [
        (11, (1, 0, 0, 0, 0, 0, 11)),
        (13, (1, 1, 0, 0, 0, 0, 12)),
    ]
    for d, profile in remaining:
        print(d, profile)

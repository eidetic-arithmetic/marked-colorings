"""Matching bounds used in Shared-Pair.md. Run with assertions enabled."""
from itertools import combinations

from opposite_shifts import bits, ideals, lifts


def matching(left, excluded, neighbors):
    """Map each matched right vertex to its distinct left partner."""
    partner = {}

    def augment(i):
        nonlocal seen
        for j in bits(neighbors[i] & ~seen):
            if (seen >> j) & 1:
                continue
            seen |= 1 << j
            if j not in partner or augment(partner[j]):
                partner[j] = i
                return True
        return False

    for i in bits(left):
        seen = excluded
        augment(i)
    assert len(set(partner.values())) == len(partner)
    for j, i in partner.items():
        assert (left >> i) & 1 and not ((excluded >> j) & 1)
        assert (neighbors[i] >> j) & 1
    return len(partner)


def check(k, n, expected, count):
    sites = list(map(set, combinations(range(n), k)))
    neighbors = [sum(1 << j for j, b in enumerate(sites) if not a & b)
                 for a in sites]
    families = lifts(k, n, *ideals(k))
    assert len(families) == count
    worst = max(size - matching(left, excluded, neighbors)
                for size, left, _ in families
                for _, _, excluded in families)
    assert worst == expected
    print(k, n, count**2, worst)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for problem in [(2, 5, 1, 2), (3, 7, 5, 6), (3, 8, 1, 6),
                    (4, 9, 21, 72), (4, 10, 14, 72), (4, 11, 1, 72)]:
        check(*problem)

"""The shifted seed pairs for Nine-Inverse.md."""
from collections import Counter
from itertools import combinations

from opposite_shifts import ideals, lifts


def check():
    number, masks = ideals(4)
    assert len(masks) == 72
    pairs = lifts(4, 9, number, masks)
    sites = list(combinations(range(9), 4))
    triangle = sum(1 << i for i, a in enumerate(sites) if a[1] < 3)
    leaves = {1, 2, 3}
    centered = sum(1 << i for i, a in enumerate(sites)
                   if (a[0] == 0 and a[1] < 4) or leaves.issubset(a))
    winners = Counter()
    for s, f, _ in pairs:
        for t, _, g in pairs:
            covered = (f | g).bit_count()
            assert covered < 94 or s + t <= 100
            if covered < 96:
                continue
            assert sorted((s, t)) == [45, 51] and not f & g
            if s > t:
                assert f in (triangle, centered)
                winners[f] += 1
    assert winners == {triangle: 6, centered: 1}
    print("72 ideals, 5184 pairs, 6 triangle and 1 centered up to reversal")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()

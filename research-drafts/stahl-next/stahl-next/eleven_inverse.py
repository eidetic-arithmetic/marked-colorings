"""Shifted equality pairs. See Eleven-Inverse.md."""
from itertools import combinations

from opposite_shifts import ideals, lifts


def check():
    number, masks = ideals(5)
    assert len(masks) == 37145
    pairs = lifts(5, 11, number, masks)
    sites = list(combinations(range(11), 5))
    first = sum(1 << i for i, a in enumerate(sites) if a[2] < 5)
    last = sum(1 << i for i, a in enumerate(sites) if a[2] >= 6)
    tested = winners = 0
    for i, (s, f, _) in enumerate(pairs):
        if 2*s < 362:
            break
        for j in range(i, len(pairs)):
            t, _, g = pairs[j]
            if s+t < 362:
                break
            tested += 1
            if (f | g).bit_count() < 362:
                continue
            assert (s,t) == (181,181) and not f & g
            assert f == first or g == last
            winners += 1
    assert (tested,winners) == (2202305,6)
    print(tested, "pairs,", winners, "winners, each with a five-point majority")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()

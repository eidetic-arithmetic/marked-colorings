"""Checks for the short-square extension of the cubical grid argument."""

from collections import Counter
from itertools import product


def check_edges():
    """Unrecorded inside sets, one possible exterior error, fixed inside bits."""
    checked = 0
    inside = [s for s in range(64) if s.bit_count() <= 3]
    # Exterior labels 0 and 1 are owned by the moving axis. The others
    # are owned by stationary axes, and -1 indicates no exterior error.
    states = [(s, a) for s in inside for a in range(-1, 4)
              if (1 <= s.bit_count() <= 3 if a < 0 else s.bit_count() == 2)]
    for (s, a), (t, b) in product(states, repeat=2):
        gap = (s ^ t).bit_count()
        cost = gap
        if a != b:
            cost += sum(1 if c >= 2 else -1 for c in (a, b) if c >= 0)
        if cost > 1:
            continue
        checked += 1
        assert gap <= 2
        if a >= 2 or b >= 2:
            assert gap == 0
        if gap == 2:
            assert a in (0, 1) or b in (0, 1)
    print(checked, "admissible ordered edges")


def check_squares():
    # Start with vertex zero in translated coordinates. Every permissible
    # closed walk of length at most four uses at most two different bits.
    outcomes = Counter()
    for lengths in product(range(3), repeat=4):
        if any(d == 2 and lengths[i - 1] and lengths[(i + 1) % 4]
               for i, d in enumerate(lengths)):
            continue
        if sum(lengths) % 2:
            continue
        assert sum(lengths) <= 4
        for steps in product((1, 2), repeat=sum(lengths)):
            current = 0
            edges = set()
            for b in steps:
                edges ^= {(current & ~b, b)}
                current ^= b
            if current:
                continue
            assert not edges or edges == {(0, 1), (0, 2), (1, 2), (2, 1)}
            outcomes[len(edges)] += 1
    print(outcomes[0], "zero boundaries,", outcomes[4], "square boundaries")


if __name__ == "__main__":
    check_edges()
    check_squares()

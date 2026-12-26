"""Numerical bounds for Two-Extra.md. All comparisons use integers."""
from math import comb
from thirteen import K


def check(n):
    budget = comb(n-2, 3) - 1
    threshold = comb(n-4, 2)
    charges = [K(g, n-6, 4)-g for g in range(threshold)]
    large = min(min(charges[9:]), comb(n-4, 4)-threshold)
    assert all(K(g, n-8, 4) >= g and K(g, n-7, 4) >= g for g in range(1, 9))

    # Largest total small diversity within each remaining charge budget.
    best = [0]*(budget+1)
    for b in range(1, budget+1):
        best[b] = max([0] + [g+best[b-charges[g]] for g in range(1, 9)
                             if charges[g] <= b])
    bounds = [best[b] for b in range(budget, -1, -large)]
    print(n, budget, charges[1:9], large, bounds)
    assert bounds == {12: [28, 16, 7], 13: [17, 8, 0], 14: [9, 1]}[n]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    # Cross-intersecting four-sets in undoing a shift.
    assert min(K(g, 6, 4)-g for g in range(1, 106)) == 14
    for n in range(12, 15):
        check(n)

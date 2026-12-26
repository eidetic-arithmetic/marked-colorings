"""Use the same deletion cost to test every projection. See Exterior-Links.md."""
from math import comb

from distinct_leaf_centers import five_unit_profiles
from upper25_tradeoff import bound, extension


def link(m, d):
    """Bound on the through-point link on m points including the center."""
    return d + extension(m, 4, 70-d)


def budgets():
    low = {}
    for j, r, ordinary, marked, rooms in five_unit_profiles():
        value = 0
        for drop, room in rooms:
            i = len(drop)
            failures = 4 if r == 3 else max(0, min(4, 10-j)) if j < 9 else 0
            cap = 799 if not i else ((0, 671, 516, 389) if failures
                                      else (0, 731, 558, 413))[i]
            value = max(value, cap - room)
        key = (j, r, len(ordinary))
        low[key] = min(low.get(key, 936), value)
    return low


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    low = budgets()
    print("Minimum size from budgets by j")
    for j in sorted({key[0] for key in low}):
        print(j, min(v for key, v in low.items() if key[0] == j))
    assert min(low.values()) == 509
    remaining = {k: v for k, v in low.items()
                 if k[:2] != (9, 2) and k != (5, 3, 2)}
    assert min(remaining.values()) == 547
    print("Minimum after selection", min(remaining.values()))
    fixed_pair = comb(14, 3)
    d = 16
    for target in (728, 644, 560, 476):
        size = fixed_pair + bound(16, 1, d)
        assert size == target
        print("One pair, deletions >=", d, "size <=", size)
        d = (1187-size+24)//25
    for m in range(10, 26):
        values = [link(m, d) for d in range(71)]
        assert values == sorted(values, reverse=True)
        assert values[0] == comb(m-1, 4)
    for d in (1, 2, 3, 6, 7, 10, 16, 20, 26, 35, 36, 40, 55, 70):
        print(d, *(link(m, d) for m in (16, 15, 14, 13, 12)))


if __name__ == "__main__":
    verify()

"""Four assignments from large and medium classes on fifteen points."""
from math import comb

from five import caps, forest
from link import types
from upper25_adaptive import allowances, survivors
from upper25_cores import sizes
from upper25_quartic_budget import MIXED


def check(first, counts, slack, choices):
    h, two, long, few, extra, small = counts
    assert len(choices) == 4
    assert choices.count("H") <= h
    assert choices.count("J") <= two
    assert choices.count("Q") <= long
    assert choices.count("F") <= max(0, few - slack // 35)
    medium = choices.count("M")
    assert medium <= 1 and not extra
    if medium:
        assert slack < 30 * small  # at least one of size 697
    quads = 4 + choices.count("Q")
    sites = choices.count("H") + 2 * choices.count("J") + 4 * choices.count("F")
    if medium:
        assert sites <= MIXED[(2,)][quads]
        assert sites + 1 <= MIXED[(3,)][quads]
    elif quads >= 6:
        assert 4 * (quads - 5) + sites <= 9
    else:
        assert sites <= MIXED[()][quads]
    print(first, "".join(map(str, counts)), slack, choices)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    bounds = allowances(15)
    assert bounds == (876, 821, 801, 766, 746, 726)
    assert max(f for (g, t, _), f in types(15, caps(15)).items()
               if g in (3, 4) and t < 3) == 731
    choices = {3: ("HFFF", "HQQQ", "HJFF", "HJFF", "HHQM", "HHJM", "HHHM"),
               4: ("HFFF", "HHQM", "HHHM")}
    for first, plans in choices.items():
        rows = (first, 4, 4, 4, 4)
        demand = comb(15, 5) + 4 * comb(14, 4)
        budget = 9 * bounds[0] + sizes(15, rows) - demand
        for counts, plan in zip(survivors((15, 4, 9, rows, budget)), plans, strict=True):
            slack = sum(x * y for x, y in zip(counts, bounds)) + sizes(15, rows) - demand
            assert slack >= 0
            check(first, counts, slack, plan)
    for j in range(4):
        assert forest(2 * j, 3, 4 - j, 0)
        if j < 3:
            assert forest(2 * j + 1, 3, 4 - j, 0)
            assert forest(2 * j, 3, 3 - j, 1)
    print("Ten plans and ten schedules")


if __name__ == "__main__":
    verify()

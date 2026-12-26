"""Remaining numerical tests after paying coincident incidences."""
from collections import Counter

from upper25_quartic_budget import candidates, hidden, paid_cycle, reserve_four


def stable_cycle(l, a, z, T):
    """Use the 13-point test at d6fb7f746 to reproduce the original 339 rows."""
    return l == 13 and a >= 2 and z <= 5 and hidden(T, len(T))


def budget():
    for row in sorted(set(candidates())):
        l, a, z, T, room = row
        if a < 2 or paid_cycle(l, a, T) or stable_cycle(l, a, z, T):
            continue
        if any(reserve_four(l, z, T, room, s) for s in (10, 11, 12)):
            continue
        yield row


def rule(l, a, z, T, room):
    j = len(T) - a
    s = sum(T) - l - a
    assert s >= 0 and z == l - 5 - j
    if j >= 4:
        if s <= j - 3:
            return "forest"
        if j == 5:
            assert s == 3 and T == (2,) * 4 + (4,) * 4
            return "four pairs"
        assert j == 4 and s in (2, 3)
        assert T.count(2) == 3 and T.count(3) <= 3 - s
        return "three pairs"
    if j == 3 and 4 * len(T) - l - a <= 1:
        return "one column"
    return "open"


def survivors():
    return [row for row in budget() if rule(*row) == "open"]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = list(budget())
    print(len(rows), Counter(rule(*row) for row in rows))
    retained = [row for row in rows if rule(*row) == "open"]
    print(len(retained), Counter(len(T) - a for l, a, z, T, room in retained))
    print(Counter(a for l, a, z, T, room in retained))

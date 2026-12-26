"""The price of a single mark after ordering surviving rows."""
from collections import Counter

from opposite_surplus import survivors
from upper25_center_restriction import excluded, remaining_rows


def rule(l, a, z, T, room):
    if len(T) != a + 3:
        return "open"
    assert z == l - 8
    s = sum(T) - l - a
    if min(T) >= 3:
        assert s <= 1 or s + T.count(3) <= 5
        return "no pair"
    if T.count(2) == 1 and T.count(3) == s == 0:
        return "first pair"
    return "open"


def remaining():
    return [row for row in current() if rule(*row) == "open"]


def current():
    for row in remaining_rows():
        l, a, z, T, room = row
        if l < 14 or l > 3 * a + (7 if len(T) == a + 3 else 8):
            continue
        if not excluded(*row):
            yield row


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = survivors()
    assert len(rows) == 218
    print(len(rows), Counter(rule(*row) for row in rows))
    retained = [r for r in rows if rule(*r) == "open"]
    print(len(retained), Counter(len(T) - a for l, a, z, T, room in retained))
    print(Counter(a for l, a, z, T, room in retained))
    now = list(current())
    print("Combined", len(now), Counter(rule(*row) for row in now))
    assert set(now) <= set(rows)

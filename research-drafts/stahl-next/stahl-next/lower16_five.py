"""Five small classes at order sixteen. See Lower-Five.md."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement as multisets

from wide_fourteen import K, SLOPES, force_points


def gap():
    for g in range(23, 1366):
        if K(g, 10, 4) > g+535:
            continue
        if g <= 287:
            force_points(g, 535, 1, 2, 15, SLOPES)
        else:
            assert 1365-K(g, 10, 4) <= 431
    for f in range(830, 1366):
        if 5*f > 16*431:
            continue
        assert (16*1001*(490*f*f-28*f*4368)
                > 182*4368*(16*431-5*f)*(5*f-16*(f-671)))


# Charges at 16, 15, 14, 13. Then individual sites and four-sets.
LARGE = (
    (209, 125, 69, 34, 1, 0),    # HM
    (292, 180, 103, 53, 2, 0),   # two through a four-set
    (319, 200, 117, 62, 0, 1),   # three or more through a four-set
    (348, 215, 123, 63, 2, 0),   # two others
    (375, 235, 137, 72, 3, 0),   # three others
    (402, 255, 151, 81, 4, 0),   # four others
    (402, 255, 151, 81, 1, 1),   # five or more others
)
ROOM = (5187, 3003, 1573, 693)
SMALL = (536, 330, 199, 121)


@cache
def charges(v):
    return tuple(map(sum, zip(*(LARGE[i] for i in v)))) if v else (0,)*6


@cache
def options(v):
    ans = []
    for size in (1, 2, 3):
        for group in sorted(set(combinations(v, size))):
            # A double cannot have a common four-set of exceptions.
            if size == 3 and group[0] < 3:
                continue
            left = list(v)
            for i in group:
                left.remove(i)
            ans.append((group, tuple(left)))
    return ans


def credit(group, i):
    *price, h, q = charges(group)
    return price[i]+h+(12-i)*q


def place(z, double, v):
    """Choose the three surplus groups. Charge every nonempty subset."""
    need = [4*SMALL[i]+charges(v)[i]-ROOM[i] for i in range(4)]

    def visit(groups, rest, two):
        if len(groups) == 3:
            if z == 5 and any(c < 3 for c in rest):
                return
            if two and sum(c >= 3 for c in rest) < 2:
                return
            yield groups, rest
            return

        for g, left in options(rest):
            if groups and g < groups[-1]:
                continue
            if z == 5 and len(g) >= 2 and g[0] < 3:
                continue
            if len(g) == 3 and not two:
                continue
            if all(sum(credit(u, i) for u in old+(g,)) >= need[i]
                   for i in range(1, len(groups)+2) for old in combinations(groups, i-1)):
                yield from visit(groups+(g,), left, two-(len(g) == 3))

    return visit((), v, double)


def counts():
    for w in range(5, 9):
        for double in range(min(w-5, 1)+1):
            z = w-double
            raw = 0
            survivors = Counter()
            for v in multisets(range(7), w+3):
                price, _, _, _, h, q = charges(v)
                if price+4*SMALL[0] > ROOM[0] or h+3*q <= 26+(q > 0):
                    continue
                if z == 5 and sum(i < 3 for i in v) > 3:
                    continue
                raw += 1
                for groups, rest in place(z, double, v):
                    assert (w, double) == (6, 0)
                    if 0 in v:
                        assert (0,) not in groups
                        if v.count(0) >= 3:
                            survivors['three HM'] += 1
                        else:
                            assert sum(i < 3 for i in v) >= 6
                            survivors['marked HM and four-sets'] += 1
                    else:
                        assert sum(i in (1, 2) for i in v) >= 7
                        assert 3 not in v
                        survivors['two triples'] += 1
            print(w, double, raw, sum(survivors.values()), dict(survivors))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    gap()
    counts()

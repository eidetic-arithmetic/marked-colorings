"""Independent cycle proof for the last rank-five profile."""
from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import comb

from five import caps, forest
from thirteen import K, force_points, small
from wide_fourteen import SLOPES


# Each option gives counts of five-sets, four-sets, triples and pairs to hit.
SITE = (1, 0, 0, 0)
TWO = (2, 0, 0, 0)
QUAD = (0, 1, 0, 0)
TRIPLE = (0, 0, 1, 0)
PAIR = (0, 0, 0, 1)
MIXED = (1, 0, 1, 0)
OPTIONS = {
    "H": (SITE,), "J": (TWO, QUAD), "B": (TWO, TRIPLE), "K": (TWO,),
    "Q": (QUAD,), "F": (TRIPLE,), "M": (MIXED,), "P": (PAIR,), "X": ()
}
CAP = dict(H=1156, J=1073, B=1017, K=982, Q=1046, F=999, M=936, P=936, X=899)


@cache
def schedule(four):
    for options in product(*(OPTIONS[t] for t in four)):
        h, q, d, p = map(sum, zip(*options))
        if forest(h, q+4, d, p):
            return True
    return False


def exception_shapes():
    # x has degree at least that of its partner in a transversal pair.
    for limit in (465, 428):
        admissible = [g for g in range(1, 1002)
                      if K(g, 10, 4) <= min(limit+g, 1001-g)]
        expected = list(range(1, 67)) + list(range(250, 287))
        assert admissible == (expected if limit == 465 else list(range(1, 13)))
    for g in range(15, 67):
        force_points(g, 465, 0, 3, 15, SLOPES)
    for g in range(250, 287):
        force_points(g, 465, 0, 2, 15, SLOPES)
    counts = [small(g, 465, 3, 1, 15) for g in range(3, 15)]
    print("Short lists", counts, sum(counts))
    assert counts == [20, 54, 60, 63, 66, 72, 87, 108, 139, 174, 46, 48]
    triples = sum(small(g, 428, 3, 0, 15) for g in range(3, 13))
    four_sets = sum(small(g, 428, 4, 1, 15) for g in range(5, 13))
    print("Above 936, prefixes for triples and four-sets", triples, four_sets)


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    exception_shapes()
    bounds = caps(16)
    assert bounds[0] == 879
    assert bounds[5] == CAP["H"]
    for t in range(1, 5):
        cap = comb(15, 4) - 2*comb(10, 4) + comb(5+t, 4) + 2
        assert cap <= CAP[{4: "J", 3: "B"}.get(t, "K")]
    for g in range(3, 12):
        free = comb(11-g, 4-g) if g <= 4 else 0
        assert 1365-comb(11, 4)+free+g <= CAP["Q"]
    covers = comb(12, 4)-2*comb(10, 4)+comb(8, 4)-comb(8, 2)
    assert covers == 3*comb(9, 2)+9 == 117
    assert 1365-comb(12, 4)+covers+12 == CAP["F"]
    assert 6*8 + 4*7 < 85
    for j in range(4):
        assert forest(2*j, 4, 3-j, 0)

    need = comb(16, 5) + 4*comb(15, 4) - 5*12
    assert need == 9768
    passed = Counter()
    missed = []
    for names in combinations_with_replacement(CAP, 10):
        large = sum(t not in "MPX" for t in names)
        if large > 5:
            continue
        cap = sum(CAP[t] for t in names)
        if not any(schedule(four) for four in combinations(names, 4)):
            missed.append((cap, "".join(names)))
            assert cap < need, names
        elif cap >= need:
            passed[large] += 1
    print("Required", need, "maximum without a schedule", max(missed))
    print("Scheduled by number above 936", sorted(passed.items()))
    assert max(missed) == (9761, "HHHXXXXXXX")
    assert passed == {2: 9, 3: 235, 4: 1285, 5: 3440}


if __name__ == "__main__":
    verify()

"""Check the restricted eleven-point alternative in mixed-two.md."""

from math import comb

from local_thirteen import shadow, subsets, verify

NAMES = 16
SPECIAL = frozenset(range(3))
SITES = [s for s in subsets(5) if 1 <= len(s & SPECIAL) <= 2]
FOUR = subsets(4)
THREE = subsets(3)
ROWS = SITES + FOUR + THREE
ORDINARY = frozenset(range(3, 11))
D = frozenset((3, 4, 5))
X, Y = D | {6}, D | {7}
ANCHORS = {
    "row": [X | {0}, X | {1}, X | {2}],
    "corner": [X | {0}, X | {1}, Y | {0}],
    "star": [X | {0}, Y | {0}, D | {0, 8}],
    "top": [X | {0}, Y | {0}, {0, 3, 4, 6, 7}],
    "swap": [X | {0}, Y | {0}, D | {0, 1},
             (ORDINARY - X) | {2}, (ORDINARY - Y) | {2}],
}


def inputs(mode):
    units = {NAMES * SITES.index(s) + c + 1
             for s, c in zip(ANCHORS[mode], (0, 1, 2, 1, 0))}

    def valid(clause):
        if len(clause) == 1 and clause[0] in units:
            return True
        assert all(1 <= abs(x) <= len(ROWS) * NAMES for x in clause)
        pos = [divmod(x - 1, NAMES) for x in clause if x > 0]
        neg = [divmod(-x - 1, NAMES) for x in clause if x < 0]
        if not neg:
            return (len(pos) == NAMES and len({r for r, _ in pos}) == 1
                    and pos[0][0] < len(SITES))
        if len(neg) == 1:
            r, c = neg[0]
            if r >= len(SITES):
                return False
            if len(pos) == 1:
                t, d = pos[0]
                if t >= len(SITES) and d == c and not ROWS[t] & ROWS[r]:
                    return True
            # Names after the three distinguished ones appear in order.
            return c >= 4 and len(pos) == r and all(
                j < r and d == c - 1 for j, d in pos)
        if pos:
            return False
        rows = sorted({r for r, _ in neg})
        if len(rows) == 1:
            return len(neg) > (1 if rows[0] < len(SITES) else 3)
        if len(rows) != 2:
            return False
        i, j = rows
        if ROWS[i] & ROWS[j]:
            return False
        common = {c for r, c in neg if r == i} & {c for r, c in neg if r == j}
        if j < len(SITES):
            return bool(common)
        return len(ROWS[i]) == len(ROWS[j]) == 4 and len(common) >= 3

    return valid


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert len(SITES) == 378
    assert min(15 * shadow(g) - 7 * g for g in range(1, 211)) == 293
    assert (15 * 3 * comb(11, 8) - 7 * len(SITES)) // 293 == NAMES
    for case in ANCHORS:
        verify("mixed-two-" + case, inputs(case))

"""The fourteen-point exclusion and payments down to two marks."""
from collections import Counter
from itertools import combinations

from upper25_adaptive import inputs, survivors
from upper25_thirteen import incidences, succeeds


def profiles():
    for row in inputs():
        l, a, z, sizes, _ = row
        if l <= 3*a+7 and next(survivors(row), None) is not None:
            yield l, a, z, sizes


def fourteen():
    for sizes in [(2, 3, 4, 4, 4), (2, 4, 4, 4, 4)]:
        match = pair = 0
        for weights, rows in incidences(14, 3, sizes):
            if succeeds(14, weights, rows, 3):
                match += 1
            else:
                # The double and the unit are the two lowest bits.
                assert weights == (2, 1) and rows[0] == 3
                assert any(r.bit_count() == 4 and r & 3 for r in rows[1:])
                assert sum(not (r & 3) for r in rows[1:]) <= 2
                pair += 1
        print("Fourteen", sizes, match, pair)
        assert (match, pair) == ((203, 6) if 3 in sizes else (496, 13))


def six(rows):
    """No collection inside six ordinary points has empty intersection."""
    for k in range(2, len(rows)+1):
        for chosen in combinations(rows, k):
            union = 0
            common = -1
            for r in chosen:
                union |= r
                common &= r
            if not common and union.bit_count() <= 6:
                return False
    return True


def payments(weights, rows):
    if sum(weights) == 2:
        yield sum(1 << i for i, w in enumerate(weights) if w), rows
        return
    for j, r in enumerate(rows):
        for i, w in enumerate(weights):
            if w and (1 << i) & r:
                yield from payments(weights[:i]+(w-1,)+weights[i+1:],
                                    rows[:j]+rows[j+1:])


def price(marks, rows):
    assert len(rows) == 4
    distinct = marks.bit_count() == 2
    ordinary = [r for r in rows if not r & marks]
    if distinct and all(r.bit_count() == 4 for r in rows):
        if all(not (r & s & ~marks) for r, s in combinations(rows, 2)):
            return "majority"
    for j, q in enumerate(rows):
        others = rows[:j]+rows[j+1:]
        sizes = sorted(r.bit_count() for r in others)
        if q & marks and q.bit_count() >= 3 and (q & ~marks).bit_count() >= 2:
            if sizes in ([3, 4, 4], [4, 4, 4]) and six(ordinary):
                return "protected"
            if distinct and sizes == [2, 4, 4]:
                if all(r & ~marks for r in others):
                    return "short"
        if not distinct or q & marks or any(q & r for r in others):
            continue
        if not six([r for r in others if not r & marks]):
            continue
        if q.bit_count() == 4 and sizes in ([3, 4, 4], [4, 4, 4]):
            if all((r & ~marks).bit_count() >= 2 for r in others):
                return "deletion"
        if q.bit_count() == 3 and sizes == [4, 4, 4]:
            if all((r & ~marks).bit_count() >= 3 for r in others):
                return "deletion"


def certificate(weights, rows):
    for marks, left in payments(weights, rows):
        reason = price(marks, left)
        if reason:
            return reason
    return "open"


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    fourteen()
    profiles_left = list(profiles())
    assert len(profiles_left) == 24
    assert {(a, z, sizes) for l, a, z, sizes in profiles_left if l == 14} == {
        (3, 7, (2, 3, 4, 4, 4)), (3, 7, (2, 4, 4, 4, 4))}
    totals = Counter()
    for l, a, z, sizes in sorted(profiles_left):
        if len(sizes) != a+2 or l == 14:
            continue
        assert z == l-7
        counts = Counter()
        for weights, rows in incidences(l, a, sizes):
            reason = certificate(weights, rows)
            counts[reason] += 1
            if reason == "open":
                # In all surviving configurations the ordinary short rows
                # are separated, except one doubled triple on three marks.
                support = (1 << len(weights))-1
                short = [r for r in rows if r.bit_count() < 4]
                if any(r & support for r in short):
                    assert l == 15 and weights == (1, 1, 1) and short == [7, 7]
                else:
                    assert all(not (r & s) for r in short for s in rows if s != r)
                    assert len(set(short)) == len(short)
        print(l, a, "".join(map(str, sizes)), sum(counts.values()), counts["open"])
        totals.update(counts)
    print("By certificate", sorted(totals.items()))
    assert totals["open"] == 212


if __name__ == "__main__":
    verify()

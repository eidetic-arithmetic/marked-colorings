from collections import Counter
from itertools import combinations


def mask(points):
    return sum(1 << point for point in points)


def maximum_intersecting(rows):
    items = sorted(rows, key=rows.get, reverse=True)
    best = 0

    def visit(options, total):
        nonlocal best
        best = max(best, total)
        if total + sum(rows[row] for row in options) <= best:
            return
        row, *tail = options
        visit([other for other in tail if row & other], total + rows[row])
        visit(tail, total)

    visit(items, 0)
    return best


def main():
    centers = [
        mask([0, 1, 2, 5, 7]),
        mask([0, 3, 4, 7, 9]),
        mask([2, 3, 5, 6, 9]),
        mask([1, 4, 5, 8, 9]),
        mask([1, 3, 6, 7, 8]),
    ]
    fresh = (1 << 10) | (1 << 11)
    ground = (1 << 12) - 1
    first = [old | (1 << (10 if old & 1 else 11)) for old in centers]
    second = [row ^ fresh for row in first]
    high = first + second
    assert len(set(high)) == 10
    for family in (first, second):
        for a, b in combinations(family, 2):
            assert (a & b).bit_count() == (3 if a & b & fresh else 2)
    assert {
        (a, b) for a, b in combinations(high, 2) if (a ^ b).bit_count() == 2
    } == set(zip(first, second))

    near, far = [], []
    rows = Counter()
    for i, j in combinations(range(5), 2):
        a, b = first[i], first[j]
        if a & b & fresh:
            b = second[j]
            near.append((first[j], b))
            rows[first[j] & b] += 2
            for high_end in near[-1]:
                rows[ground ^ high_end] += 1
        far.append((a, b))
        lens = a & b
        assert lens.bit_count() == 2
        p = lens & -lens
        q = lens ^ p
        rows[a ^ p] += 2
        rows[b ^ q] += 2
        rows[ground ^ a] += 1
        rows[ground ^ b] += 1

    index = {row: i for i, row in enumerate(high)}

    def payment(signing):
        def separates(a, b):
            return ((signing >> index[a]) ^ (signing >> index[b])) & 1

        return sum(separates(a, b) for a, b in near) + sum(
            1 - separates(a, b) for a, b in far
        )

    minimum = min(payment(signing) for signing in range(1 << len(high)))
    assert minimum == 4
    for bit in range(12):
        signing = sum(1 << i for i, row in enumerate(high) if row >> bit & 1)
        assert payment(signing) == minimum
        assert sum(weight for row, weight in rows.items() if row >> bit & 1) == 34
    assert all(row.bit_count() == 5 or (ground ^ row) in high for row in rows)
    assert not any((ground ^ row) in rows for row in rows)
    assert maximum_intersecting(rows) == 34
    assert sum(rows.values()) == 76
    print(
        f"highs={len(high)} near={len(near)} far={len(far)} minimum={minimum} "
        f"row support={len(rows)} maximum=34 defect=8"
    )


if __name__ == "__main__":
    main()

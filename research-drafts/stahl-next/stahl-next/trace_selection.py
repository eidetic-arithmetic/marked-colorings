"""Regression for the P/T choice in Opposite-Repairs.md, independently of matchings."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def triples(used):
    """All extensions up to relabeling the points not yet used."""
    for count in range(4):
        for old in combinations(range(used), count):
            yield frozenset(old + tuple(range(used, used + 3 - count))), used + 3 - count


def rows(used, length):
    if length == 0:
        yield ()
        return
    for edge, size in triples(used):
        for rest in rows(size, length - 1):
            yield (edge,) + rest


def compatible(pairs, triples, deleted):
    live = [a for a in pairs if not a & deleted]
    others = [a for a in triples if not a & deleted]
    return (all(not a & b for a, b in combinations(live, 2))
            and all(not a & b for a in live for b in others))


def possible(row, unpaid, with_triple):
    # Zero or one unpaid unit. Its point, if present, is 0.
    # For one unpaid unit a T here is forced to 0. With no unpaid
    # unit, ignore deletion of the T center, which can only help.
    triangles = row[:3 - with_triple]
    for size in range(3 - unpaid, 4):
        for chosen in combinations(range(3), size):
            options = [triangles[i] if i < len(triangles) else (0,) for i in chosen]
            for centers in product(*options):
                if size - (unpaid and 0 in centers) != 3 - unpaid:
                    continue
                if unpaid and size == 3 and centers.count(0) < 2:
                    continue  # at most two centers beside the two large classes
                pairs = [triangles[i] - {c} for i, c in zip(chosen, centers)
                         if i < len(triangles)]
                fixed = [row[2]] if with_triple and 2 in chosen else []
                deleted = {c for i, c in zip(chosen, centers) if i < len(triangles) or unpaid}
                if compatible(pairs, fixed, deleted):
                    return True
    return False


def check():
    # One arbitrary triangle last need not suffice.
    bad = ({0, 1, 2}, {3, 4, 5})
    triangle = {0, 3, 6}
    assert not any(compatible([triangle - {v}], bad, {v}) for v in triangle)
    # Three T and the two-unpaid case use only the reservation count.
    for unpaid, with_triple in product(range(2), repeat=2):
        total = 0
        for row in rows(unpaid, 3):
            if unpaid and with_triple and 0 in row[2]:
                continue
            assert possible(row, unpaid, with_triple), row
            total += 1
        print("unpaid", unpaid, "PPT" if with_triple else "PPP", total)


if __name__ == "__main__":
    check()

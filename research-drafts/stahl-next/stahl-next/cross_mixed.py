"""Sharp cross-intersection sums at ranks (4,2) and (4,3). See cross-mixed.md."""
from functools import cache
from itertools import combinations, permutations
from math import comb as C


def bound(n, r, g):
    """At least g distinct r-sets with empty intersection, at least one four-set."""
    assert r in (2, 3) and g in (3, 4) and n >= 4+r
    if r == 2:
        return 3*C(n-3, 2)+n if g == 3 else 2*C(n-2, 2)+3
    return 7*C(n, 2)-25*n+63 if g == 3 else 6*C(n-4, 2)+4*(n-4)+5


@cache
def masks(n, r):
    return tuple(sum(1 << i for i in row) for row in combinations(range(n), r))


def extensions(s, r):
    """All traces on s points. Give the remaining entries consecutive new labels."""
    for j in range(min(s, r)+1):
        for x in masks(s, j):
            yield x | (((1 << (r-j))-1) << s)


def columns(rows):
    return tuple(sorted(sum(((e >> i) & 1) << j for j, e in enumerate(rows))
                        for i in range(max(rows).bit_length())))


@cache
def seeds(r, g):
    if g == 1:
        return (((1 << r)-1,),)
    result = {}
    for rows in seeds(r, g-1):
        for x in extensions(max(rows).bit_length(), r):
            if x not in rows:
                block = rows+(x,)
                key = min(columns(p) for p in permutations(block))
                result[key] = block
    return tuple(result.values())


def placements(rows):
    seen = set()
    for x in extensions(max(rows).bit_length(), 4):
        if all(x & e for e in rows):
            key = columns(rows+(x,))
            if key not in seen:
                seen.add(key)
                yield x


def certify(left, right, limit):
    """Disjoint pairs of candidates. Only the final matching is used."""
    target = len(left)+len(right)-limit
    if target <= 0:
        return
    pairs = {}
    adjacent = {b: [a for a in left if not a & b] for b in right}

    def augment(b):
        for a in adjacent[b]:
            if a not in pairs:
                pairs[a] = b
                return True
        for a in adjacent[b]:
            if a in seen:
                continue
            seen.add(a)
            if augment(pairs[a]):
                pairs[a] = b
                return True
        return False

    for b in right:
        seen = set()
        augment(b)
        if len(pairs) >= target:
            break
    assert len(pairs) == len(set(pairs.values())) >= target
    assert pairs.keys() <= set(left) and set(pairs.values()) <= set(right)
    assert all(not a & b for a, b in pairs.items())


def check(r, g):
    shapes = places = 0
    for rows in seeds(r, g):
        common = rows[0]
        for b in rows:
            common &= b
        if common:
            continue
        shapes += 1
        for x in placements(rows):
            places += 1
            t = max(4+r, max(rows+(x,)).bit_length())
            y = bound(t, r, g)
            d = bound(t+1, r, g)-y
            delta = bound(t+2, r, g)-y-2*d
            tests = [(t+i, 0, bound(t+i, r, g)) for i in range(4)]
            for n, j, limit in tests+[(t, 1, d), (t, 2, delta)]:
                left = [a for a in masks(n, 4-j) if all(a & b for b in rows)]
                right = [b for b in masks(n, r-j) if b & x]
                certify(left, right, limit)
    print('rank', r, 'minimum', g, 'shapes', shapes, 'placements', places)


def verify():
    for r in (2, 3):
        for g in (3, 4):
            check(r, g)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

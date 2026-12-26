"""Hard one-pair estimates in Upper-Hard.md."""

from functools import cache
from itertools import combinations
from math import comb as C

from cross_mixed import bound
from pair_approximation import covers, hit


def samples(left=(4,)*4, mask=0, cells=()):
    """The four rows may be disjoint. They must be distinct with empty core."""
    regions = (7, 11, 13, 14, 3, 5, 6, 9, 10, 12)
    if mask == len(regions):
        if all(sum(n for j, n in cells if j & pair == pair) < 4 for pair in regions[4:]):
            yield cells+tuple((1 << i, n) for i, n in enumerate(left))
        return
    region = regions[mask]
    for n in range(1+min(left[i] for i in range(4) if region >> i & 1)):
        rest = tuple(v-n*(region >> i & 1) for i, v in enumerate(left))
        yield from samples(rest, mask+1, cells+((region, n),))


@cache
def patterns():
    rows = set()
    for members in samples():
        points = [j for j, v in members for _ in range(v)]
        pairs = [(a, b) for a, b in combinations(range(len(points)), 2)
                 if points[a] | points[b] == 15]
        p = len(pairs)
        assert p <= 12
        if p == 12:
            assert any(j.bit_count() == 3 and v == 3 for j, v in members)
        if p == 11:
            for k in (3, 4):
                total = sum(all(i in c or j in c for i, j in pairs)
                            for c in combinations(range(len(points)), k))
                assert total == (4 if k == 4 else 0)
        sizes = tuple(sum(v for j, v in members if j & i) for i in range(16))
        rows.add((p, sizes))
    return sorted(rows)


def small(n, limit):
    """n is the order of the four-uniform problem."""
    v = {10: sum(C(5, i)*C(n-5, 4-i) for i in (2, 3, 4))}
    for p, sizes in patterns():
        own = sum((-1)**i.bit_count()*C(n-j, 4) for i, j in enumerate(sizes))
        v[p] = max(own, v.get(p, 0))
    for r in range(11):
        a = min(limit, covers(n, 4, r, 4))
        b = max(w - max(C(n-6, 2)*j-C(j, 2)-(n-8)*min(3*j, C(j, 2))
                        for j in range(p-r+1))
                for p, w in v.items() if p >= r)
        yield a+b


def large(n):
    m = n-2
    a = C(m, 2)
    b = C(m, 3)-C(m-3, 3)+1
    d = C(m-4, 2)-1
    h = bound(m, 3, 4)
    one = C(m-1, 3)-C(m-4, 3)
    two = one+C(m-3, 2)+16
    q = a-C(m-4, 2)
    # Fully shifted or Z empty.
    yield 10*C(n-5, 2)+10*(n-5)+10
    yield 2*a+2*b
    # Z has a common point.
    yield a+1+q+2*b+d
    joint = max(m-1+one, q+C(m-1, 3)-C(m-3, 3))
    both = max(2*b, b+d, b+C(m, 3)-2*C(m-4, 3)+C(m-5, 3))
    yield a+joint+both
    # Z nontrivial, at least one primed list empty.
    trivial = max(3, C(m-1, 2)-C(m-5, 2))
    yield a+h-4+b+d
    yield a+h-4+trivial+b
    yield a+h+16+b
    # Both primed lists nonempty. X is the larger unprimed list.
    assert trivial+1 <= b-d
    yield a+two+2*b-d
    yield a+h+16+b+1
    yield a+h+1+b+hit(m, 3, 9, 3)


@cache
def hard(n):
    """Unforced allowance on the original n-point ground."""
    assert n >= 18
    return max(max(small(n-2, 2*(n-4)+18)), max(large(n-2)))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print(len(patterns()), 'sample patterns')
    for n in range(18, 31):
        print(n, hard(n))
    assert hard(26) == 1961

"""Direct checks for Bare-Contraction.md. Standard library, assertions on."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, factorial


def mask(points):
    return sum(1 << i for i in points)


def choose(bits, k):
    points = [i for i in range(bits.bit_length()) if (bits >> i) & 1]
    return map(mask, combinations(points, k))


def classes(k, h):
    r = k - 1
    m = 2 * r + h
    ground = (1 << (m + 2)) - 1
    x, y = 1 << m, 2 << m
    bare = ground ^ x ^ y
    if h == 1:
        red = bare ^ mask(range(r))
        blue = bare ^ mask(range(r - 1, 2 * r - 1))
    else:
        red = mask(range(k))
        blue = bare ^ red
        special = mask(range(k // 2 - 1)) | mask(range(k, k + k // 2))

    def color(site):
        if site & (x | y) == x | y:
            return 0 if site & red else 1
        if site & x:
            return 0 if site & red else h + 1
        if site & y:
            return 1 if site & blue else 2
        if site in (red, blue):
            return int(site == blue)
        if h == 1:
            return 2
        delta = 2 * (site & red).bit_count() - k
        if delta:
            return 2 if delta > 0 else 3
        return 2 if (site & special).bit_count() % 2 else 3

    names = {site: color(site) for site in choose(ground, k)}
    cores = [ground] * (h + 2)
    for site, name in names.items():
        cores[name] &= site
        for other in choose(ground ^ site, k):
            assert names[other] != name
    assert not any(cores)
    return bare, red, names


def intervals(order, r):
    twice = order + order
    return [mask(twice[i:i + r]) for i in range(len(order))]


def capacity(windows):
    # Exact recursion on all intersecting subsets of the cyclic windows.
    if not windows:
        return 0
    a, *rest = windows
    return max(capacity(rest), 1 + capacity([b for b in rest if b & a]))


def check(k, h):
    r = k - 1
    m = 2 * r + h
    bare, red, names = classes(k, h)
    assert capacity(intervals(tuple(range(m)), r)) == r
    licensed = {}
    for a in choose(bare, r):
        if h == 2 and abs(2 * (a & red).bit_count() - r) > 1:
            continue
        hits = Counter(names[t] for t in choose(bare ^ a, k))
        licensed[a] = sum(hits[c] == 0 for c in range(2, h + 2))
        if h == 2:
            if k % 2:
                assert hits[2] == hits[3] == (k + 1) // 2
            elif licensed[a]:
                assert licensed[a] == 1
                assert a & red == mask(range(k // 2 - 1))
    if h == 1:
        assert sum(licensed.values()) == 2
        count = comb(m, r)
    else:
        count = comb(k, r // 2) * comb(k, k // 2) * (1 if k % 2 else 2)
    assert len(licensed) == count

    # Enumerate labeled cyclic orders up to rotation for the small cases.
    if h == 2 and k <= 5:
        orders = (tuple(p for pair in zip((0,) + a, b) for p in pair)
                  for a, b in product(permutations(range(1, k)),
                                      permutations(range(k, 2 * k))))
        size = factorial(k - 1) * factorial(k)
    elif h == 1 and k <= 5:
        orders = ((0,) + p for p in permutations(range(1, m)))
        size = factorial(m - 1)
    else:
        return len(names), count, 0
    multiplicities = Counter()
    for order in orders:
        win = intervals(order, r)
        multiplicities.update(win)
        if h == 2:
            assert sum(licensed[a] for a in win) <= int(k % 2 == 0)
    assert set(multiplicities) == set(licensed)
    assert all(n * count == m * size for n in multiplicities.values())
    return len(names), count, size


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Please enable assertions")
    print("width rank sites rows circles-enumerated")
    for width in (1, 2):
        for rank in range(5 - width, 9):
            print(width, rank, *check(rank, width))

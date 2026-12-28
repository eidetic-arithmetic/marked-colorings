"""The split K5 on four binary coordinates and its higher-dimensional lifts."""

from collections import Counter
from itertools import combinations, permutations


def edge(x, y):
    return tuple(sorted((x, y)))


def orbit(x, y, mask):
    return min(edge(x, y), edge(mask ^ x, mask ^ y))


def change(x, signs=156):
    x &= 15
    if x < 8:
        return signs >> x & 1
    return 1 - (signs >> (15 ^ x) & 1)


def check_four():
    blocks = [[0, 1], [2, 5], [3, 7], [4], [6]]
    group = {x: i for i, part in enumerate(blocks) for x in part}
    heavy = "01 25 37".split()
    light = "02 04 13 16 26 34 45 46 57 67".split()
    w = Counter()
    links = {}
    for s in heavy + light:
        x, y = map(int, s)
        if s in light:
            links[group[x], group[y]] = x
            links[group[y], group[x]] = y
        if x ^ y == 7:
            y ^= 15
        assert (x ^ y).bit_count() == 1
        assert (change(x) != change(y)) == (s in light)
        w[orbit(x, y, 15)] = 1 + (s in heavy)
    assert len(w) == 13 and len(links) == 20
    assert min(sum(q for (x, y), q in w.items() if change(x, z) != change(y, z))
               for z in range(0, 256, 2)) == 4
    use = Counter()
    for tri in combinations(range(5), 3):
        path = []
        for i, a in enumerate(tri):
            x, y = links[a, tri[i-1]], links[a, tri[(i+1) % 3]]
            path += [x] if x == y else [x, y]
        odd = 0
        for a, b in zip(path, path[1:] + path[:1]):
            if a ^ b == 7:
                b ^= 15
                odd ^= 1
            use[orbit(a, b, 15)] += 1
        assert odd
    assert use == {e: 3 if q == 1 else 4 for e, q in w.items()}
    costs = []
    for start in range(8):
        for order in permutations(range(4)):
            x, g = start, 0
            for i in order:
                y = x ^ (1 << i)
                if not w[orbit(x, y, 15)]:
                    break
                g += change(x) != change(y)
                x = y
            else:
                costs.append(g)
    assert min(costs) == 3
    print(f"signings=128 R=4 P=10/3 geodesic readings={len(costs)} min={min(costs)}")
    return w


def lift(w, last):
    for d in range(4, last+1):
        mask = (1 << d)-1
        assert all((x ^ y).bit_count() == 1 and 0 <= x < y <= mask for x, y in w)
        loads = Counter()
        for (x, y), q in w.items():
            loads[x ^ y] += q
        assert loads == {1 << i: 4 for i in range(d)}
        assert sum(q for (x, y), q in w.items() if change(x) != change(y)) == 10
        nw = Counter()
        for (x, y), q in w.items():
            u, v = x | ((x & 1) << d), y | ((y & 1) << d)
            t = y | ((x & 1) << d)
            nw[orbit(u, t, 2*mask+1)] += q
            if t != v:
                nw[orbit(t, v, 2*mask+1)] += q
        w = nw
    print(f"lifts through dimension {last}, each direction 4, target cost 10")


if __name__ == "__main__":
    lift(check_four(), 100)

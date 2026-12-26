"""Test the integer addresses and the two row layers in Theorem 23."""

from collections import Counter
from itertools import product
from math import prod

from check_higher_tensor import apply


def block(q, xi, incoming):
    """Make a list of compressed trials with four shared address fields."""
    m = 4*q-1
    c = q*q
    labels = range(1, m+1)
    a, u = xi//c, xi//q
    gamma, delta, tau = 4*u-a, 4*xi+2*a-4*u, 16*xi+a-8*u
    assert (gamma, delta, tau) == (m*a, ((2*q-1)**2+1)*a, m*m*a)
    interior = list(product(range(1, m-1), repeat=2))
    positions = list(product(labels, repeat=2))
    x = dict.fromkeys(positions, a)
    R = incoming
    for i, (r, s) in enumerate(interior):
        spare = m if i+1 == len(interior) else m-1
        x[r, s] -= R
        x[r, spare] += R
        x[spare, s] += R
        x[spare, spare] -= R
        R *= c
    H = {i: [j for j in labels if (i & j).bit_count() % 2 == 0]
         for i in labels}
    y = {w: delta-v for w, v in apply(x, H, 2).items()}
    z = {w: delta-v for w, v in apply(y, H, 2).items()}
    assert x[1, 1]+incoming == a and z[m-2, m-2]+R == a
    for array in (x, y, z):
        assert min(array.values()) >= 0 and sum(array.values()) == tau
    trials = [('Y', r, s, 0, 0, y[r, s]) for r, s in positions]
    for w, dest in zip(interior[1:], interior):
        assert x[w] == z[dest]
        trials.append(('X', *w, *dest, x[w]))
    border = sorted(set(positions)-set(interior))
    supply = [[w, x[w]] for w in [interior[0]]+border if x[w]]
    demand = [[w, z[w]] for w in [interior[-1]]+border if z[w]]
    while supply and demand:
        n = min(supply[-1][1], demand[-1][1])
        trials.append(('X', *supply[-1][0], *demand[-1][0], n))
        for side in supply, demand:
            side[-1][1] -= n
            if not side[-1][1]:
                side.pop()
    assert not supply and not demand
    return R, trials, gamma, delta


def check(powers):
    b = len(powers)
    Q = 64*b*powers[-1]**2*prod((q*q)**((4*q-3)**2) for q in powers)
    width = (4*powers[-1]-1).bit_length()
    xi = Q//(64*b)
    R = 1
    trials = []
    levels = []
    for j, q in enumerate(powers):
        R, rows, gamma, delta = block(q, xi, R)
        trials.extend((j, *row) for row in rows)
        levels.append((gamma, delta))
    assert R*powers[-1]**2 == xi
    filler = Q-sum(row[-1] for row in trials)
    assert filler*2 >= Q
    trials.append((-1, 'F', 0, 0, 0, 0, filler))

    # Recover each right reading on sector zero by its tag and pattern.
    def digits(i):
        return tuple((i >> v) & 1 for v in range(width))

    recovered = Counter()
    active = []
    for j, tag, r, s, u, v, n in trials:
        names = set()
        words = []
        if tag == 'Y':
            words = [('Y', (r, s))]
        if tag == 'X':
            words = [('X', (r, s)), ('Z', (u, v))]
        for array, word in words:
            for i, x in enumerate(word):
                names.add((j, array, i, digits(x)))
        for name in names:
            recovered[name] += n
        active.append((j, names, n))
    count = 0
    for j, q in enumerate(powers):
        gamma, delta = levels[j]
        labels = range(1, 4*q)
        for array, i, x in product('XYZ', range(2), labels):
            assert recovered[j, array, i, digits(x)] == gamma
        # All spillover of the right readings is blocked by sector two.
        for point in product(labels, repeat=2):
            for ortho, equal in ('XY', 'YZ'):
                bad = set()
                for i, v in enumerate(point):
                    for x in labels:
                        if (v & x).bit_count() % 2:
                            bad.add((j, ortho, i, digits(x)))
                        if v != x:
                            bad.add((j, equal, i, digits(x)))
                good = sum(n for h, names, n in active
                           if h == j and names.isdisjoint(bad))
                assert good == delta and good+(Q-delta) == Q
                count += 1
    print("powers", powers, "labels", len(recovered), "rows", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for example in [(2,), (2, 2, 4), (2, 4, 8)]:
        check(example)

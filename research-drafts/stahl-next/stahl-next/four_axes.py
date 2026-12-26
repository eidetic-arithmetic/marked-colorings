"""Classify four-coordinate palettes, then verify the certificates of Four-Axes.md."""
from collections import Counter
from itertools import permutations, product
from axis_walks import PALETTE, check_file


def patterns():
    complement = tuple(PALETTE.index(v ^ 7) for v in PALETTE)
    recolor = [tuple(PALETTE.index(sum(((v >> i) & 1) << p[i] for i in range(3)))
                     for v in PALETTE) for p in permutations(range(3))]
    cubes = []
    for p in permutations(range(4)):
        images = [sum(((x >> i) & 1) << p[i] for i in range(4)) for x in range(16)]
        cubes.extend(tuple(y ^ t for y in images) for t in range(16))
    edges = [(x, x | (1 << i)) for x, i in product(range(16), range(4))
             if not (x >> i & 1)]
    seen = set()
    for others in product(range(6), repeat=7):
        for first in (0, 6):
            small = (first,) + others
            x = small + tuple(complement[t] for t in reversed(small))
            if x in seen:
                continue
            price = 4*(x.count(6) + sum(not PALETTE[x[i]] & PALETTE[x[j]]
                                        for i, j in edges))
            if price > 21:
                continue
            orbit = {tuple(p[x[i]] for i in g) for p in recolor for g in cubes}
            seen.update(orbit)
            dim = sum(any(x[j] != x[j ^ (1 << i)] for j in range(16))
                      for i in range(4))
            yield ''.join(map(str, min(orbit))), (dim, price)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    classes = dict(patterns())
    dist = Counter(classes.values())
    print('Dimensions and charges', sorted(dist.items()))
    assert dist == {(2, 16): 1, (3, 16): 2, (4, 12): 2, (4, 16): 14, (4, 20): 29}
    full = {x for x, (d, _) in classes.items() if d == 4}
    certified = check_file('four_axes.txt')
    assert certified <= full
    rest = full - certified
    print('Checked', len(certified), 'remaining', sorted(rest))
    assert rest == {'0001514251424333', '0001012255434333', '0000111254443333',
                    '0015152415242433', '0001011254434333'}

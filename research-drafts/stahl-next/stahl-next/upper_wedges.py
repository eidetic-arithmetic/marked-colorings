"""The five- and six-edge cover counts in Upper-Wedges.md."""

from math import comb as C

from cross_mixed import seeds


def covers(edges, n):
    """Count the four-sets meeting every edge by inclusion-exclusion."""
    masks = [0]
    for edge in edges:
        masks += [v | edge for v in masks]
    return sum((-1)**i.bit_count()*C(n-v.bit_count(), 4) for i, v in enumerate(masks))


def verify():
    for r, cost in ((5, 5), (6, 16)):
        count = 0
        for sample in seeds(2, r):
            if max(sum((x >> i) & 1 for x in sample) for i in range(2*r)) > r-2:
                continue
            values = [C(n, 2)-cost-covers(sample, n) for n in range(16, 21)]
            for _ in range(5):
                assert values[0] >= 0
                values = [y-x for x, y in zip(values, values[1:])]
            count += 1
        print('edges', r, 'samples', count)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()

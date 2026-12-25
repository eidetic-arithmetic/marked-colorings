"""Two doubles and four units are impossible. See one-double.md."""
from collections import Counter

from link import combine, types
from no_triple import test
from paid_centers import allowances, charges, profiles
from triple_units import splits


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    for n in range(16, 29):
        classes = types(n, caps(n))
        initial = [allowances(classes, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for j, d, a, u in profiles(n, 8, caps, initial, 1):
            for k in range(2):
                if not 0 <= u-k < n-12:
                    continue
                maximum = 1 if k else (4 if n == 16 else 2)
                for f in range(min(maximum, a)+1):
                    row = n, 8, j, d, a, u, k, f
                    for c, total, strict in splits(*row, caps, charge, slack):
                        assert k == 1 and n >= 20-f, row
                        for long in range(min(a, total)+1):
                            limit = min(2*d, strict, total-long)
                            for many in range(limit//2+1):
                                for three in range(min(d-many, limit-2*many)+1):
                                    reason = test(n, j-c, u, a, d+c, k, f,
                                                  long, three, many, limit=5-f)
                                    assert reason, (row, c, long, three, many)
                                    counts[f, reason] += 1
        combine.cache_clear()
    print('two doubles and four units', sorted(counts.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

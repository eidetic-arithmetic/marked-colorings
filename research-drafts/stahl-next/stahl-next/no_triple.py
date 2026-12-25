"""A first failure has maximum weight at most two. See no-triple.md."""
from collections import Counter

from link import combine, types
from paid_centers import allowances, charges, profiles
from triple_units import splits


def test(n, r, u, a, d, k, f, long, three, many, limit=4):
    """d includes the small classes with just two exceptions."""
    assert 2 <= r <= 4 and k <= u and f <= a
    two = d-three-many
    assert two >= 0
    base = u+2*(a+d)+three
    if r == 2 and base+5*long+6*many < 85:
        return 'sorted 11'
    if r == 3 and base+2*long+3*many < 42:
        return 'sorted 12'

    # Raise the assignment count to its upper bound and pay for
    # the most expensive entries first. These choices favor a saving.
    eligible = three if n >= 20 else 0
    pay3 = min(limit, eligible)
    pay2 = min(limit-pay3, two)
    pay_long = min(f, long)
    paid = k+2*(f-pay_long)+3*pay3+2*pay2
    singles = u-k
    pairs = a-long-(f-pay_long)+two-pay2
    triples = eligible-pay3
    blocks = long-pay_long
    assert min(singles, pairs, triples, blocks) >= 0

    for m, need in ((10, 126), (11, 85), (12, 42)):
        costs = [1]*singles+[2]*pairs+[3]*triples+[m-4]*blocks
        if len(costs) >= n-m:
            total = paid+(m-4)*pay_long+sum(costs[:n-m])
            if total < need:
                return str(m)
    return None


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    rows = Counter()
    counts = Counter()
    for n in range(18, 32):
        T = caps(n)
        classes = types(n, T)
        initial = [allowances(classes, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for W in (7, 8):
            if (W == 7 and n > 26) or (W == 8 and n < 19):
                continue
            k = W-7
            for j, d, a, u in profiles(n, W, caps, initial, k):
                if not 0 <= u-k < n-12:
                    continue
                for f in range(min(k, a)+1):
                    if W == 8 and n < 20-f:
                        continue
                    row = (n, W, j, d, a, u, k, f)
                    for c, total, strict in splits(*row, caps, charge, slack):
                        rows[W] += 1
                        for long in range(min(a, total)+1):
                            limit = min(2*d, strict, total-long)
                            for many in range(limit//2+1):
                                for three in range(min(d-many, limit-2*many)+1):
                                    reason = test(n, j-c, u, a, d+c, k, f,
                                                  long, three, many)
                                    assert reason, (row, c, long, three, many)
                                    counts[W, reason] += 1
        combine.cache_clear()
    for W in (7, 8):
        print('no triple, mass', W, 'rows', rows[W],
              sorted((why, v) for (w, why), v in counts.items() if w == W))


if __name__ == '__main__':
    from five import caps
    verify(caps)

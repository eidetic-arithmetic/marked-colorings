"""Small orders for the one-point palette growth lemma."""
from math import comb


def margin(n, limit, target):
    """Minimum uncovered count over all core profiles with r >= target."""
    best = comb(n, 5)
    for r in range(target, n * limit // (n - 5) + 1):
        # The loss 5-j for a class with a common core of size j.
        budget = 5 * r - n * (r - limit)
        for a in range(budget // 5 + 1):
            for b in range((budget - 5 * a) // 4 + 1):
                left = budget - 5 * a - 4 * b
                m = n - b
                assert m >= 5 and a + b <= r
                cap = min(comb(n - 1, 4) - comb(n - 6, 4) + 1,
                          comb(m - 1, 4) if m >= 10 else comb(m, 5))
                for c in range(min(r - a - b, left // 3) + 1):
                    for d in range(min(r - a - b - c, (left - 3 * c) // 2) + 1):
                        # Make as many remaining cores size four as possible.
                        e = min(r - a - b - c - d, left - 3 * c - 2 * d)
                        f = r - a - b - c - d - e
                        total = (a * cap + c * comb(m - 2, 3)
                                 + d * comb(m - 3, 2) + e * (m - 4) + f)
                        best = min(best, comb(m, 5) - total)
    return best


def verify():
    # The earlier starting order in three-marks.md.
    assert margin(10, 5, 9) == 114
    for m in (12, 13):
        limit = m - 8
        for n, target in ((m - 2, m - 5), (m - 1, m - 3), (m, m)):
            gap = margin(n, limit, target)
            print(n, limit, target, gap)
            assert gap > 0
            limit = target - 1


if __name__ == '__main__':
    verify()

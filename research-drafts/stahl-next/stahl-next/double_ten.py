"""Mass ten forces ten distinct marks. See double-ten.md."""
from collections import Counter

from link import combine, types
from mass_ten import arrangements, expensive, hm_room, hm_test
from paid_centers import allowances, charges, profiles


def check(n, j, d, a, u, charge, slack, before, after):
    for z in range(5, 10):
        limit = 10 if z <= 7 else 2*z-10
        for k in range(max(0, u-n+13), min(z-5, u)+1):
            for f in range(min(a, limit-k)+1):
                if not expensive(n, u, a, k, f):
                    continue
                row = n, 10, j, d, a, u, k, f
                for c in range(1 if n < 18 else j+1):
                    if not hm_test(row, c, charge, slack):
                        continue
                    before[z, k] += 1
                    assert k > 0
                    if u-k >= 2 and hm_room(row, c, charge, slack, 2, 1,
                                             repeated=True) >= 0:
                        # With three copies at one mark its group must be a
                        # singleton. These are the only cases needing a check.
                        assert (z, k) == (7, 2) or (z, k, f) == (9, 4, 4)
                        if z == 9:
                            assert [s for tag, s, dup, lost in arrangements(z, k)
                                    if s[0] == 1 and not dup] == [(1, 3)]
                        else:
                            assert n >= 26
                    for tag, sizes, dup, lost in arrangements(z, k):
                        assert tag == 'ordinary'
                        if not hm_test(row, c, charge, slack, lost):
                            continue
                        assert z == 9
                        after[sizes] += 1
                        if sizes in ((1, 1), (4,)):
                            assert (n, j, c, d, a, u) in (
                                (22, 4, 0, 0, 11, 8), (23, 4, 0, 0, 11, 9))
                            assert k+len(dup) == 4
                        elif sizes == (1, 1, 1):
                            assert f >= 4
                        elif sizes == (1, 2):
                            assert f == 5 and n >= 20
                        elif sizes == (1, 3):
                            assert f == 4
                        else:
                            assert sizes == (2, 2) and f >= 3


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    before, after = Counter(), Counter()
    for n in range(16, 31):
        rows = types(n, caps(n))
        table = [allowances(rows, m) for m in range(9, 13)]
        charge, slack = charges(n, caps)
        for j, d, a, u in profiles(n, 10, caps, table, 4):
            check(n, j, d, a, u, charge, slack, before, after)
        combine.cache_clear()
    print('double at ten, after initial test', sorted(before.items()))
    print('double at ten, after group test', sorted(after.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

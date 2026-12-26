"""Core sizes for lower traces on sixteen points. See Lower-Cores.md."""
from itertools import combinations_with_replacement
from math import comb


def charge(m, t):
    """Shortfall from a star on m points for a nonempty class of core size t."""
    return 0 if not t else comb(m-1, 4) - comb(m-t, 5-t)


def core_lists(m, p):
    """All cores of size >=2. Ignore the costs of cores of size <=1."""
    limit = (m-9+p)*comb(m-1, 4)-comb(m, 5)
    bonus = m*(p-3) - (m-9+p)
    if p == 5:
        bonus += 1  # at least one class has empty core
    for size in range(1+limit//charge(m, 2)):
        for ts in combinations_with_replacement(range(2, 6), size):
            if (sum(ts)-size >= bonus
                    and sum(charge(m, t) for t in ts) <= limit):
                yield ts


def above(ts, *patterns):
    return any(all(a >= b for a, b in zip(ts, pattern, strict=True))
               for pattern in patterns)


def verify():
    if not __debug__:
        raise RuntimeError("assertions required")
    for m in (12, 13):
        # p >= 7, even without a zero core.
        star = comb(m-1, 4)
        for t in range(2, 6):
            assert 4*charge(m, t) >= (star-1)*(t-1)
        assert (star-1)*(m-1) > 4*star
        assert (star-1)*(4*m-(m-2)) > 4*((m-2)*star-comb(m, 5))
        assert not list(core_lists(m, 6))

    for m in (12, 13, 14):
        lists = list(core_lists(m, 5))
        for ts in lists:
            assert len(ts) >= 5
            tail = ts[-5:]
            assert above(tail, (4, 4, 4, 4, 4), (2, 4, 5, 5, 5),
                         (3, 4, 4, 4, 5), (3, 3, 4, 5, 5))
        print(m, "large cores", len(lists))

    # The remaining fourteen-point case. Mark mass w lies off a double and unit.
    m = 14
    limit = 10*715-comb(m, 5)
    for w in range(3, 6):
        count = 0
        for ts in core_lists(m, 5):
            if len(ts) == 5:
                continue  # two singleton assignments at distinct points are possible
            for z in range(4, 11+w-len(ts)):
                s = 10+w-len(ts)-z
                if sum(ts)+s < 28+w:
                    continue
                if z == 4 and s < w:
                    continue
                room = limit-69*z-126*s-sum(charge(m, t) for t in ts)
                if room < 0:
                    continue
                count += 1
                assert len(ts) == 6
                assert above(ts, (3, 5, 5, 5, 5, 5), (4, 4, 5, 5, 5, 5))
                assert s <= w and z == 4+w-s
                assert room < 4*(165-69)
        print(m, "outside weight", w, "remaining rows", count)


if __name__ == "__main__":
    verify()

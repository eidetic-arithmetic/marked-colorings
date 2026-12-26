"""Two intersecting families after replacing stars. See losses-eleven.md."""
from thirteen import K, force_points, two_point_shadow
from wide_fourteen import SLOPES


def cores(f, g):
    """Lower bounds on the number of exceptions using a common pair."""
    L = 210-f
    if K(g, 5, 4) > L+g:
        return
    assert g >= 43
    if g < 52:
        force_points(g, L, 1, 2, 10, SLOPES)
        yield g-2
        return
    M, p = f-g, f-126
    # Both variance estimates multiplied by 11*462.
    lower = 11*63*(9*f*f-3*462*f)
    if 11*M < 5*f or lower > 462*(11*M-5*f)*(5*f-11*p):
        return
    assert M >= 90
    assert lower > 462*((11*90-5*f)*(5*f-11*p)+22*(M-90)*(M-p))
    # Two further points have degree at least 91.
    D = L+g
    A = [d for d in range(g+1)
         if max(91, 84-D+max(K(d, 5, 4), g-d)+d)
         <= min(M, 84-K(g-d, 4, 3)+d)]
    for d in A:
        for b in A:
            if b <= d:
                for r in range(max(0, d+b-g), min(56, b)+1):
                    if two_point_shadow(g, d, b, r, 5) <= D:
                        yield r


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert all(3*g <= 2*(K(g, 5, 4)-g) for g in range(1, 8))
    assert all(K(g, 5, 4)-g >= 14 for g in range(8, 21))
    peaks = []
    for f in range(189, 197):
        R = 2*(f-189)
        peak = -1
        for g in range(42-R, 127):
            for r in cores(f, g):
                u = max(a for a in range(71) if K(a, 4, 3) <= 56-r)
                peak = max(peak, g-r+u)
                if f == 196:
                    assert g == r == 56 and u == 0
        assert peak+R < 21
        peaks.append(peak)
    assert peaks == [9, 8, 7, 4, 1, 0, 0, 0]
    assert [g for g in range(12, 28) if K(g, 5, 4)-g <= 14] == [21]
    force_points(21, 14, 0, 3, 10, SLOPES)
    print('eleven, triangle outliers by size 189 through 196', peaks)


if __name__ == '__main__':
    verify()

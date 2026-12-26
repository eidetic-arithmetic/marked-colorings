"""Seven marks and five-extension choices. See Upper-25-Seven.md."""
from functools import cache
from math import comb

from exterior_links import link
from exterior_spectrum import shadow
from five import caps
from upper25_balance import capacity, split
from upper25_cores import star
from upper25_tradeoff import bound


def integer_variance(m, f, lo, hi):
    """The extremal degree vector has at most one interior entry."""
    a, b, c = comb(m-5, 5), comb(m-6, 4), comb(m-8, 2)
    v = comb(m, 5)
    r = (5*f - m*lo) % (hi-lo) if hi > lo else 0
    var = (m*hi - 5*f) * (5*f - m*lo) - m*r*(hi-lo-r)
    return m*comb(m-2, 4)*((a+c)*f*f - c*v*f) <= v*(b-c)*var


@cache
def rounded(m, d):
    """No original pair inside the restriction."""
    if m == 10:
        return 126
    top = min(split(m, d, 8), link(m, d))
    previous = rounded(m-1, d)
    for f in range(min(star(m), m*top//5, m*previous//(m-5)), -1, -1):
        lo, hi = max(0, f-previous), min(f, top)
        while m*hi >= 5*f:
            new = star(m) - shadow(f-hi, m-6, 4)
            if hi <= new:
                if integer_variance(m, f, lo, hi):
                    return f
                break
            hi = new
    raise AssertionError("The empty family passes")


@cache
def other(m, d):
    """At most three original transversal pairs."""
    best = min(caps(m)[3], capacity(m, d), bound(m, 0, d))
    if d <= 15:
        return best
    pair = 0
    if d <= 35:
        pair = comb(m-2, 3) + min(bound(m, 1, d), 2*split(m, d, 7))
    return min(best, max(pair, rounded(m, d)))


@cache
def total(m, j, needed):
    if not j:
        return 0 if not needed else -10**8
    return max(other(m, d) + total(m, j-1, needed-d)
               for d in range(min(70, needed)+1))


def four(m):
    return star(m) - comb(m-5, 4) + 5


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for m in range(12, 26):
        values = [other(m, d) for d in range(71)]
        assert values == sorted(values, reverse=True)
        assert four(m) <= caps(m)[4]

    remaining = {}
    for m in range(13, 26):
        for h in range(1, 4):
            for a in range(m-1-h):
                j = m-2-h-a
                for c in range(a+1):
                    def room(u=0, marked=0, dh=0, da=0, leaf=False):
                        # u ordinary four-pair classes, da marked ones, dh marked HM.
                        l = m - u - marked
                        assert l >= 12
                        left = max(0, c-u-da)
                        table = caps(l)
                        loss = 25-m + dh + (u+da)*(l-4)
                        hm = table[5] - (comb(l-6, 3)+1 if leaf else 0)
                        return (total(l, j, 126-c) + (h-dh)*hm
                                + left*four(l) + (a-u-da-left)*table[4]
                                + loss - comb(l, 5) - (7-marked)*star(l))

                    slack = room()
                    if slack < 0:
                        continue
                    assert h >= 2
                    # No marked unit centers three classes of either kind.
                    for dh in range(min(2, h)+1):
                        if a >= 3-dh:
                            assert room(marked=1, dh=dh, da=3-dh) < 0
                    for r in range(min(a, 14-h)+1):
                        u = a-r
                        if any(room(v) < 0 for v in range(min(u, m-12)+1)):
                            continue
                        if h == 3:
                            # Two centers in one block. At most two more
                            # centers, so two four-pair classes repeat there.
                            if r > 5:
                                continue
                            assert r >= 4 and m-u >= 13
                            assert room(u, marked=1, da=2, leaf=True) < 0
                            continue
                        assert h == 2 and 9 <= r <= 12
                        assert 20 <= m <= 22 and slack <= 65
                        assert min(caps(m)[4], four(m)) - caps(m)[3] > slack
                        assert 9*(m-11) > slack
                        remaining.setdefault((m, j), []).append((r, slack))
    for (m, j), values in remaining.items():
        print(m, j, min(r for r, s in values), max(s for r, s in values))


if __name__ == '__main__':
    verify()

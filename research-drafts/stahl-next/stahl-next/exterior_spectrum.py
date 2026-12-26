"""A common deletion cost across all projections. See Exterior-Spectrum.md."""
from functools import cache
from math import comb

from exterior_links import link
from large_thirteen import shadow
from upper25_tradeoff import bound

shadow = cache(shadow)


def variance(m, f, lo, hi):
    """Necessary degree variance inequality in KG(m,5), m >= 11."""
    a, b, c = comb(m-5, 5), comb(m-6, 4), comb(m-8, 2)
    v = comb(m, 5)
    return (m * comb(m-2, 4) * ((a+c)*f*f - c*v*f)
            <= v * (b-c) * (m*hi-5*f) * (5*f-m*lo))


def possible(m, f, hi, previous):
    """Maximize the upper variance among degrees passing the shadow test."""
    lo = max(0, f-previous)
    if m*lo > 5*f:
        return False
    hi = min(hi, f)
    while m*hi >= 5*f:
        if shadow(f-hi, m-6, 4) <= comb(m-1, 4)-hi:
            return variance(m, f, lo, hi)
        hi -= 1
    return False


@cache
def spectrum(m, d):
    """Cap on a restriction to m points with original deletion number d."""
    if m == 10:
        return 126
    cap = link(m, d)
    previous = spectrum(m-1, d)
    for f in range(min(comb(m-1, 4), m*cap//5), -1, -1):
        if possible(m, f, cap, previous):
            return f
    raise AssertionError("The empty family passes")


def sizes(d):
    original = min(936, bound(16, 0, d))
    for start, cap in ((3, 906), (6, 839), (7, 804), (8, 799)):
        if d >= start:
            original = min(original, cap)
    return tuple(min(original, base, spectrum(16-i, d))
                 for i, base in enumerate((936, 731, 558, 413)))


@cache
def costs():
    """Keep the largest deletion count at each identical vector of charges."""
    best = {}
    for d in range(71):
        counts = sizes(d)
        cost = tuple(maximum-f for maximum, f in zip((936, 731, 558, 413), counts))
        best[cost] = d
    assert best[(0, 0, 0, 0)] >= 0
    return sorted(((d, cost) for cost, d in best.items()), reverse=True)


def room(j, o, i):
    m = 16-i
    small = (429, 270, 157, 82)[i]
    ordinary = (209, 125, 69, 34)[i]
    marked = (348, 215, 123, 63)[i]
    return ((7-i) * comb(m-1, 4) - comb(m, 5) + 12*i -
            j*small - (o-i)*ordinary - (12-j-o)*marked)


def maximum(j, o):
    """Nonincreasing deletion counts of small classes, with one budget per order."""
    rooms = tuple(room(j, o, i) for i in range(o+1))
    if min(rooms) < 0:
        return None
    best = -1
    choices = costs()

    def visit(left, start, bs, score):
        nonlocal best
        if not left:
            best = max(best, score)
            return
        for k in range(start, len(choices)):
            d, cost = choices[k]
            if score + left*d <= best:
                break
            if all(x <= y for x, y in zip(cost, bs)):
                visit(left-1, k, tuple(y-x for x, y in zip(cost, bs)), score+d)

    for large in range(13-j):
        if 27*large <= rooms[0]:
            visit(j, 0, (rooms[0]-27*large,)+rooms[1:], large)
    return best


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for d in (0, 1, 2, 3, 5, 6, 7, 8, 15, 16, 20, 25, 26, 35, 36, 40, 55, 70):
        print(d, "spectral caps", *(spectrum(m, d) for m in range(16, 12, -1)),
              "small caps", *sizes(d))
    for d, leaves, cap in ((3, 3, 906), (6, 2, 839), (7, 2, 804), (8, 2, 790)):
        assert comb(15, 4)-comb(15-leaves, 4)+bound(16, leaves, d) == cap
    results = []
    for j in range(5, 13):
        row = [maximum(j, o) for o in range(min(3, 12-j)+1)]
        print(j, row)
        results.extend(x for x in row if x is not None)
    print("Maximum", max(results))
    assert max(results) < 126


if __name__ == "__main__":
    verify()

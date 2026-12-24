"""Choose a class on fourteen before restricting to twelve. See middle-fifteen.md."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as multisets, product

from link import types
from surplus_fifteen import margin, rows, total


# Charges at fifteen and fourteen, then single sites and four-sets.
HM = (125, 69, 1, 0)
STRICT = ((215, 123, 2, 0), (235, 137, 3, 0),
          (255, 151, 4, 0), (255, 151, 1, 1))
OTHER = ((180, 103, 2, 0), (200, 117, 0, 1))+STRICT


def add(*groups):
    return tuple(map(sum, zip(*groups))) if groups else (0,)*4


@cache
def allowances(x, slack):
    return {v for u, w in product(multisets(OTHER, x.other), multisets(STRICT, x.strict))
            if (v := add(*((HM,)*x.hm+u+w)))[0] <= x.fee()+slack}


def choices(Y, slack):
    """Keep the two surplus points separate and combine all other centers."""
    pos = [x for x in Y if x.extra()]
    rest = total([x for x in Y if not x.extra()])
    for L in product(*(allowances(x, slack) for x in pos)):
        used = sum(a[0]-x.fee() for a, x in zip(L, pos))
        if used <= slack:
            for Q in allowances(rest, slack-used):
                yield L, Q


def budget(Y, j, pos, L, w):
    """Slack over 163 per small class after the better first deletion."""
    values = []
    for v, (_, charge, a, q) in zip(pos, L):
        extra = w-charge-(total(Y).fee(14)-v.fee(14))
        saved = v.hm+11*(v.other+v.strict)-(a+10*q)
        values.append(margin(Y, j, (v,))-extra-saved)
    return min(values)


def verify(caps):
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in (14, 15):
        for (g, t, _), size in types(n, caps(n)).items():
            if t == 4:
                item = OTHER[int(g >= 3)]
            else:
                item = STRICT[min(g-2, 3)]
            assert (715 if n == 14 else 1001)-size >= item[15-n]
    counts = Counter()
    cases = 0
    peak = {}
    for Y, j, s, slack in rows(3, Counter()):
        if (j, s) != (4, 2):
            continue
        cases += 1
        pos = [x for x in Y if x.extra()]
        assert len(pos) == 2 and all(x.count() >= x.weight for x in Y)
        for L, Q in choices(Y, slack):
            _, w, a, q = add(*L, Q)
            left = budget(Y, j, pos, L, w)
            if left < 0:
                counts['charge'] += 1
                continue
            bound = 163+left//4
            top = peak.get(q, (0, 0))
            peak[q] = max(a, top[0]), max(bound, top[1])
            # Even the allowance of one outlier from the triangle works.
            assert 16*(a+1)+56*q < 630 and bound <= 212
            if bound <= 198 and 7*(a+2)+27*q <= 236:
                counts['triple'] += 1
            elif bound <= 194 and 7*(a+1)+27*q <= 236 and a+5+4*q <= 41:
                counts['triple or five sites'] += 1
            else:
                assert 2*(a+2)+7*q <= 52
                counts['pair'] += 1
    assert cases == 41
    print('Four small at fifteen, distributions', cases, sorted(counts.items()))
    print('Four-sets, maxima of individual sites and cheapest charge', sorted(peak.items()))


if __name__ == '__main__':
    from five import caps
    verify(caps)

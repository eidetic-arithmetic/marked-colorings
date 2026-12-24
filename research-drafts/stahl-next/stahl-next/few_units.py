"""Weight profiles at fourteen. See few-units.md."""
from collections import Counter
from itertools import combinations_with_replacement as multisets, product
from math import comb as C
from typing import NamedTuple

from link import types
from retained_fourteen import allowances


class Center(NamedTuple):
    weight: int
    hm: int
    other: int
    strict: int  # large non-HM at a double with no common quadruple

    def colors(self):
        return self.hm+self.other+self.strict

    def cost(self):
        return 69*self.hm+103*self.other+123*self.strict


def total(centers):
    return Center(*(sum(p[k] for p in centers) for k in range(4)))


def options(d, i, weight, surplus):
    top = weight+surplus
    hm = (weight == 0 or (weight == 1 and d+i >= 6) or
          (weight == 2 and d >= 6))
    strict = weight == 2 and d < 3
    for n in ([top] if surplus else range(top+1)):
        for h in range(n+1 if hm else 1):
            yield Center(weight, h, 0 if strict else n-h, n-h if strict else 0)


def profiles(selected):
    """Enumerate point counts up to permutations preserving the weights."""
    for d, i in product(range(9), range(15)):
        w = 2*d+i
        if not 5 <= d+i <= 14 or w > 16 or not selected(d, i):
            continue
        for v in (-1, 0, 1, 2):  # -1 represents the absence of a surplus
            if v >= 0 and (14-d-i, i, d)[v] == 0:
                continue
            for extra in (options(d, i, v, True) if v >= 0 else [None]):
                for doubles in multisets(options(d, i, 2, False), d-(v == 2)):
                    for units in multisets(options(d, i, 1, False), i-(v == 1)):
                        rest = doubles+units
                        all_points = rest + ((extra,) if extra else ())
                        profile = total(all_points)
                        j = 5+w-profile.colors()
                        slack = 1573-165*j-profile.cost()
                        if j >= 4 and slack >= 0:
                            yield d, i, extra, rest, j, slack


def restriction(extra, rest, j):
    if not extra:
        return
    _, u, r, p = total(rest)
    B = 693+extra.hm+10*(extra.other+extra.strict)-34*u-53*r-63*p
    if B < 86*j:
        return 'size'
    possible = [y for y in rest if y.colors() < y.weight or
                y.weight+extra.weight > 2]
    if len(possible) <= 1:
        t = min(j, (330*j-742)//209) if possible else 0
        if B < 112*j-22*t-4*min(t, j-4):
            return 'second ground'


def hm_bound(d, i, extra, rest):
    if d <= 1 and 8 <= d+i <= 10:
        distinct = sum(y.hm > 0 for y in rest)
        if extra and extra.weight == 1 and extra.hm:
            distinct += 1
        if distinct > max(6, 2*(d+i-6)):
            return 'six-point blocks'


def cycles(row, costs, forest):
    d, i, extra, rest, j, slack = row
    _, u, r, p = total(rest+((extra,) if extra else ()))
    assert (j, bool(extra)) in ((4, True), (5, False))
    assert not extra or extra.weight > 0
    if d+i == 6:
        u = int(extra.hm > 0)  # at most one distinct surviving site
    high = allowances((715-s, g, t) for (g, t, _), s in costs.items() if t < 4)
    other = allowances((715-s, g, t) for (g, t, _), s in costs.items())
    counts = [0, 0]
    for a in multisets(high, p):
        for b in multisets(other, r):
            if sum(l for l, g, t in a+b) > slack+123*p+103*r:
                continue
            choices = {(u, 0, 0, 0)}
            for l, g, t in a+b:
                choices = ({(h+g, f, s, z) for h, f, s, z in choices} |
                           {(h, f+(t == 4), s+(t == 3), z+(t == 2))
                            for h, f, s, z in choices if t >= 2})
            if any(forest(*args) for args in choices):
                counts[0] += 1
            else:
                m = j+9
                assert (u+sum(g for l, g, t in a+b))*m*C(m-6, 4) < 5*C(m, 5)
                counts[1] += 1
    return tuple(counts)


def verify(caps, forest):
    if not __debug__:
        raise RuntimeError('Assertions required')
    counts = Counter()
    costs = types(14, caps(14))
    final = []
    for row in profiles(lambda d, i: d >= 2 or i > 8-2*d):
        d, i, extra, rest, j, slack = row
        test = restriction(extra, rest, j) or hm_bound(d, i, extra, rest)
        if test:
            counts[test] += 1
        else:
            counts['cycles'] += 1
            final.append((d, i, j, slack, cycles(row, costs, forest)))
    assert counts == {'size': 99, 'second ground': 52,
                      'six-point blocks': 9, 'cycles': 7}
    print('fourteen, at most one double and eight units of mass', sorted(counts.items()))
    print('seven profiles and cycle checks', final)


if __name__ == '__main__':
    from five import caps, forest
    verify(caps, forest)

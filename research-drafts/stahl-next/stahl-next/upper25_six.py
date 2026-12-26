"""Marked-center multiplicities at weight six. See Upper-25-Six.md."""
from collections import Counter
from itertools import combinations_with_replacement
from math import comb

from upper25_seven import caps, four, star, total


def placements(h, a):
    if h:
        for i in range(a+1):
            for j in range(min(1, a-i)+1):
                yield (i, j)
    else:
        for triple in combinations_with_replacement(range(a+1), 3):
            if sum(triple) <= a and triple[0] <= 1:
                yield triple


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for l in range(12, 26):
        assert caps(l)[4]-four(l) >= l-8
    for h in range(2):
        counts = Counter()
        for m in range(13, 26):
            for a in range(m-2-h):
                j = m-3-h-a
                for c in range(a+1):
                    def room(u, marked=0, dh=0, da=0):
                        l = m-u-marked
                        assert l >= 12
                        z = min(c, u+da)
                        loss = 25-m+dh+4*z+(u+da-z)*(l-4)
                        table = caps(l)
                        return (total(l, j, 126-c) + (h-dh)*table[5]
                                + (c-z)*four(l) + (a-u-da-c+z)*table[4]
                                + loss - comb(l, 5) - (6-marked)*star(l))

                    if room(0) < 0:
                        continue
                    counts['initial'] += 1
                    for placement in placements(h, a):
                        ordinary = a-sum(placement)
                        if any(room(i) < 0 for i in range(min(ordinary, m-12)+1)):
                            continue
                        counts['ordinary'] += 1
                        if not any(room(i, 1, h if p == 0 else 0, number) < 0
                                   for p, number in enumerate(placement)
                                   for i in range(min(ordinary, m-13)+1)):
                            raise AssertionError((m, h, j, a, c, placement))
        print(h, counts['initial'], counts['ordinary'], 0)


if __name__ == '__main__':
    verify()

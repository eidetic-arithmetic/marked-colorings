"""Degree and size bounds for ordinary palette growth with disjoint rows."""

from collections import Counter
from itertools import combinations_with_replacement
from math import comb

from upper25_cores import hm, sizes, star
from upper25_deficient import hidden


def candidates(order, rows, slack):
    """Color counts and core size lists after the two cycle tests."""
    empty_cap = hm(order) if order > 10 else 126
    target = comb(order, 5) - rows * (order - 4)
    for minimum_degree in range(2, 5):
        names = order + minimum_degree - 6
        need_to_hide = minimum_degree + 3
        for count in range(names + 1):
            if any(h - (h + rows) // 3 >= need_to_hide
                   and order - (h + rows) // 3 >= 10 for h in range(count + 1)):
                continue
            for cores in combinations_with_replacement(range(2, 6), count):
                if count >= need_to_hide:
                    schedule = tuple(sorted(cores[-need_to_hide:] + (4,) * rows))
                    if hidden(schedule, len(schedule)):
                        continue
                for singletons in range(names - count + 1):
                    empty = names - count - singletons
                    if singletons + sum(cores) < minimum_degree * order - slack:
                        continue
                    if empty * empty_cap + singletons * star(order) + sizes(order, cores) >= target:
                        yield minimum_degree, empty, singletons, cores


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in range(13, 19):
        for rows in range(min(n // 4, 4) + 1):
            slack = n - 16 if rows == 4 else 1
            remaining = list(candidates(n, rows, slack))
            if n == 13:
                assert remaining == [(2, 0, 5, (5, 5, 5, 5))]
            elif rows <= 3:
                assert not remaining
            else:
                assert all(d == 2 and len(cores) >= 7 for d, z, s, cores in remaining)
            print(n, rows, slack, len(remaining), Counter(len(row[-1]) for row in remaining))


if __name__ == "__main__":
    verify()

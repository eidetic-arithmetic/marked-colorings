"""Replay the seven-point obstruction in seven-fourteen.md."""
from itertools import combinations
from local_thirteen import verify


def subsets(ground, size):
    return [frozenset(s) for s in combinations(sorted(ground), size)]


def inputs():
    core, outside = frozenset(range(7)), frozenset(range(7, 13))
    rows = [s for k in range(5, 10) for s in subsets(core | outside, k)]
    four, six = set(range(4)), set(range(6))
    fixed = {(frozenset([0, 1, 7, 8, 9]), 4),
             (frozenset([2, 3, 10, 11, 12]), 5)}
    fixed.update((core, c) for c in four)
    order = subsets(core, 5)
    choices = set()
    for x in subsets(outside, 3):
        for a in subsets(core, 5):
            choices.add(frozenset((x | q, c) for q in subsets(a, 2)
                                  for c in (4, 5)))

    def read(literal):
        r, c = divmod(abs(literal) - 1, 6)
        return rows[r], c

    def legal(clause):
        pos = {read(t) for t in clause if t > 0}
        neg = {read(t) for t in clause if t < 0}
        if not neg:
            if len(pos) == 1:
                return pos <= fixed
            if frozenset(pos) in choices:
                return True
            sites = {s for s, c in pos}
            if len(sites) != 1:
                return False
            s, = sites
            return (len(s) == 5 and len(s & outside) <= 3
                    and {c for t, c in pos} == (four if len(s & core) >= 3 else six))
        if len(neg) == 1:
            s, c = next(iter(neg))
            if not pos and len(s) == 5 and len(s & core) >= 3 and c >= 4:
                return True
            if s in order and 1 <= c <= 3:
                if pos == {(t, c-1) for t in order[:order.index(s)]}:
                    return True
            if len(pos) != 1:
                return False
            t, d = next(iter(pos))
            return c == d and s < t
        if pos:
            return False
        if len({s for s, c in neg}) == 1:
            s = next(iter(neg))[0]
            if len(s) == 9 and len(s & core) == 6 and four == {c for t, c in neg}:
                return True
            limit = {5: 1, 6: 3, 9: 4}.get(len(s), 6)
            return len(neg) > limit
        if len(neg) != 2:
            return False
        (s, c), (t, d) = sorted(neg, key=lambda item: len(item[0]))
        return (len(s) == 5 and len(s & outside) <= 3 and len(t) == 8
                and not s & t and c == d and c < 5)

    return legal


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify('seven-fourteen', inputs())

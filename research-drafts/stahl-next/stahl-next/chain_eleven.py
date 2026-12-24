"""Replay the common triple and connected traces in chain-eleven.md."""
from local_thirteen import verify, subsets

U = frozenset(range(11))
FIRST = frozenset(range(4))
SECOND = frozenset(range(4, 8))


def inputs():
    five = subsets(5)
    rows = [s for k in range(5, 10) for s in subsets(k)]
    traces = subsets(4) + subsets(3)
    limit = 4 * (len(rows) + len(five))

    def read(literal):
        if abs(literal) > limit:
            i, j = divmod(abs(literal)-limit-1, len(traces))
            assert i in (0, 1)
            return 'part', traces[j], i
        i, c = divmod(abs(literal)-1, 4)
        if i >= len(rows):
            return 'ball', five[i-len(rows)], c
        return 'set', rows[i], c

    order = [s for s in five if not FIRST & s]
    positive = {frozenset([('part', FIRST, 0)]), frozenset([('part', SECOND, 1)])}
    for a in (FIRST, SECOND):
        positive.update(frozenset(('set', s, c) for s in five if not s & a)
                        for c in range(3))

    def legal(clause):
        pos = frozenset(read(l) for l in clause if l > 0)
        neg = frozenset(read(l) for l in clause if l < 0)
        if not neg:
            if pos in positive:
                return True
            u, s, c = next(iter(pos))
            return u == 'set' and len(s) == 5 and pos == {('set', s, d) for d in range(4)}
        if len(neg) == 1:
            u, s, c = next(iter(neg))
            if u == 'set' and s in order and c in (1, 2):
                if pos == {('set', t, c-1) for t in order[:order.index(s)]}:
                    return True
            if len(pos) != 1:
                return False
            v, t, d = next(iter(pos))
            if u == 'part':
                return v == 'set' and t == U - s and d < 3
            if u != 'set' or c != d:
                return False
            return (v == 'set' and s < t) or (v == 'ball' and len(s | t) <= 6)
        if pos:
            if len(pos) != 1:
                return False
            v, t, d = next(iter(pos))
            if v != 'part':
                return False
            return any(u == 'part' and c == d and len(s) != len(t) and not s & t
                       and neg - {(u, s, c)} == {('set', U-t, i) for i in range(3)}
                       for u, s, c in neg)
        if len(neg) == 2:
            (u, s, c), (v, t, d) = neg
            if u == v == 'part':
                return s == t or (c == d and len(s) == len(t) == 4 and not s & t)
            if u == v == 'set':
                return ((s == t and len(s) == 5) or (c == d and c < 3 and not s & t))
        if len({(u, s) for u, s, c in neg}) != 1:
            return False
        u, s, c = next(iter(neg))
        return len(neg) >= 4 and (u == 'ball' or (u == 'set' and len(s) <= 8))
    return legal


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify('chain-eleven', inputs())

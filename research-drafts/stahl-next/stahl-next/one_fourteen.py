"""Independent replay for the eight-point cases in one-fourteen.md."""
from itertools import permutations, product
from local_thirteen import verify
from seven_fourteen import subsets

D = frozenset(range(8))
H = frozenset(range(8, 13))
R = frozenset([8, 9])
T = frozenset([10, 11])
C = frozenset(range(4))


def representatives(blocks):
    """Sort within each block, then take the least word over name permutations."""
    def ordered(word):
        return tuple(c for block in blocks for c in sorted(word[i] for i in block))

    candidates = set()
    for word in product(range(4), repeat=sum(map(len, blocks))):
        if max(word.count(c) for c in range(4)) <= 5:
            candidates.add(ordered(word))
    return sorted(w for w in candidates if all(
        w <= ordered([p[c] for c in w]) for p in permutations(range(4))))


def inputs(kind):
    rows = [s for k in range(5, 10) for s in subsets(D | H, k)]
    boundary = 6 * len(rows)
    if kind == 'pair':
        words = representatives([range(3), range(3, 6), range(6, 8)])
        windows = [(D - {i}) | (T if i < 3 else R) for i in range(8)]
        second = T | {3, 4, 5}
        assert len(words) == 188
    else:
        assert kind == 'wedge'
        words = representatives([range(2), range(2, 4), range(4, 7), [7]])
        windows = [(D - {i}) | (T if i <= 2 else R) for i in range(1, 8)]
        windows.append(D - {0})
        second = T | {0, 3, 4}
        assert len(words) == 359

    def read(literal):
        assert 1 <= abs(literal) <= boundary
        r, c = divmod(abs(literal) - 1, 6)
        return rows[r], c

    def outside(sites):
        return frozenset((s, c) for s in sites for c in (4, 5))

    positives = {frozenset([(D, c)]) for c in C}
    positives.update(frozenset((t, c) for t in subsets(D, 5)) for c in C)
    positives.add(frozenset([(R | {0, 1, 2}, 4)]))
    for i in D:
        positives.add(outside(q | p for q in subsets(D - {i}, 3) for p in subsets(H, 2)))
    if kind == 'pair':
        positives.add(frozenset([(second, 5)]))
    else:
        positives.add(outside([second]))
        for p in subsets(H, 2):
            positives.add(outside(p | q for q in subsets(D, 3)))
            positives.add(outside((H - p) | q for q in subsets(D, 2)))

    def legal(clause):
        selectors = [l for l in clause if abs(l) > boundary]
        if selectors:
            if len(selectors) > 1:
                return set(clause) == set(range(boundary+1, boundary+1+len(words)))
            index = -selectors[0] - boundary - 1
            if not (0 <= index < len(words)) or len(clause) != 2:
                return False
            other, = set(clause) - set(selectors)
            return other < 0 and read(other) in zip(windows, words[index])

        pos = frozenset(read(l) for l in clause if l > 0)
        neg = [read(l) for l in clause if l < 0]
        if not neg:
            if pos in positives:
                return True
            s = next(iter(pos))[0]
            if len(s) != 5 or len(s & H) > 3:
                return False
            colors = C if len(s & H) <= 1 else range(6)
            return pos == {(s, c) for c in colors}
        if pos:
            if len(neg) != 1 or len(pos) != 1:
                return False
            s, c = neg[0]
            t, d = next(iter(pos))
            return c == d and s < t
        if len(neg) == 1:
            s, c = neg[0]
            return len(s) == 5 and len(s & H) <= 1 and c not in C
        if len({s for s, c in neg}) == 1:
            return len(neg) > {5: 1, 7: 3, 9: 4}.get(len(neg[0][0]), 6)
        if len(neg) != 2:
            return False
        (s, c), (t, d) = neg
        if s & t:
            return False
        if c == d and c < 5:
            return True
        return (kind == 'wedge' and len(s) == len(t) == 5
                and len(s & H) == len(t & H) == 2 and c >= 4 and d >= 4)

    return legal


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for branch in ('pair', 'wedge'):
        verify('one-fourteen-' + branch, inputs(branch))

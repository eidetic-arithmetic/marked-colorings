"""Check the two-mark projections and all four cases in two-fourteen.md."""
from itertools import combinations, permutations
from local_thirteen import verify
from one_fourteen import representatives
from seven_fourteen import subsets

U = frozenset(range(12))
CORE = frozenset(range(4))
REAL = frozenset(range(5))
ALL = frozenset(range(6))


def inputs(case):
    size = 7 if case == 1 else 8
    D = frozenset(range(size))
    H = U - D
    # Fixed ordinary exception and the opposite exception without its mark.
    first, second, blocks = {
        1: ({0, 1, 7, 8, 9}, {2, 3, 10, 11}, [2, 2, 3]),
        2: ({0, 1, 2, 8, 9}, {3, 4, 5, 10, 11}, [3, 3, 2]),
        3: ({0, 1, 2, 8, 9}, {3, 4, 5, 10}, [3, 3, 2]),
        4: ({0, 1, 2, 8, 9}, {3, 4, 10, 11}, [1, 2, 2, 3]),
    }[case]
    words = representatives([range(sum(blocks[:i]), sum(blocks[:i+1]))
                             for i in range(len(blocks))])
    if case == 4:
        words = [w for w in words if len(set(w[1:])) <= 3]
    assert len(words) == {1: 104, 2: 188, 3: 188, 4: 207}[case]
    rows = [s for k in range(4, 10) for s in subsets(U, k)]
    boundary = 30 * len(rows)

    def literal(group, s, c):
        return 6 * (group * len(rows) + index[s]) + c + 1

    index = {s: i for i, s in enumerate(rows)}
    # Group 0 for ordinary symbols, 1 and 2 for the two unions,
    # 3 and 4 for a four-set missing all but possibly c.
    def read(l):
        r, c = divmod(abs(l)-1, 6)
        group, i = divmod(r, len(rows))
        s = rows[i]
        assert 0 <= group <= 4
        if group:
            assert c in REAL and len(s) <= 8
        else:
            assert len(s) >= 5
        return group, s, c

    def plain(s, c):
        return literal(0, frozenset(s), c)

    positive = set()
    for c in CORE:
        positive.add(frozenset([plain(D, c)]))
        positive.add(frozenset(plain(s, c) for s in subsets(D, 5)))
    positive.add(frozenset([plain(first, 4)]))
    if case == 2:
        positive.add(frozenset([plain(second, 5)]))

    def ordinary(traces):
        return frozenset(plain(t, c) for t in traces for c in (4, 5))

    def missing(traces):
        return frozenset(literal(g, t, 4) for t in traces for g in (3, 4))

    negative = set()
    if case == 1:
        for triple in subsets(H, 3):
            for a in subsets(D, 5):
                positive.add(ordinary(triple | q for q in subsets(a, 2)))
            positive.add(missing((H - triple) | q for q in subsets(D, 2)))
            for a in subsets(D, 6):
                negative.add(frozenset(-plain(a | triple, c) for c in CORE))
    else:
        for path in permutations(H):
            pairs = [frozenset([path[i], path[j]]) for i, j in [(0, 2), (0, 3), (1, 3)]]
            positive.add(ordinary(p | q for p in pairs for q in subsets(D, 3)))
        if case == 4:
            for j in range(1, 8):
                positive.add(ordinary((first & H) | q for q in subsets(D-{j}, 3)))
                negative.add(frozenset(-plain((D-{j}) | (first & H), c) for c in CORE))
            for p in subsets(H, 2):
                positive.add(ordinary(r | q for r in (p, H-p) for q in subsets(D, 3)))
                positive.add(missing(r | q for r in (p, H-p) for q in subsets(D, 2)))

    windows = []
    for i in range(size):
        w = D - {i}
        if case == 4:
            if i:
                w = w | (first & H)
        elif i not in first:
            w = w | (first & H)
        elif case != 4:
            w = w | (second & H)
        windows.append(w)
        if case in (1, 3) and i in first:
            assert len(w) == 8 and second <= w
            for colors in combinations(REAL, 4):
                negative.add(frozenset(-literal(1, w, c) for c in colors))

    def legal(clause):
        selectors = [l for l in clause if abs(l) > boundary]
        if selectors:
            if len(selectors) > 1:
                return set(clause) == set(range(boundary+1, boundary+1+len(words)))
            j = -selectors[0]-boundary-1
            if not (0 <= j < len(words)) or len(clause) != 2:
                return False
            rest, = set(clause) - set(selectors)
            g, w, c = read(rest)
            return (rest < 0 and (w, c) in zip(windows, words[j])
                    and (g == 0 or (g == 1 and case in (1, 3) and len(w) == 8)))
        pos = {read(l) for l in clause if l > 0}
        neg = {read(l) for l in clause if l < 0}
        if not neg:
            if frozenset(clause) in positive:
                return True
            g, t, c = next(iter(pos))
            if g == 0 and len(t) == 5:
                colors = CORE if len(t | D) <= 9 else ALL
                return pos == {(0, t, r) for r in colors}
            if len(t) != 4 or any(s != t for j, s, r in pos):
                return False
            for i in (1, 2):
                if len(D | t) <= 8 and pos == {(i, t, d) for d in CORE}:
                    return True
                for d in REAL:
                    if pos == {(i, t, r) for r in REAL-{d}} | {(i+2, t, d)}:
                        return True
            return False
        if pos:
            if len(pos) != 1 or len(neg) != 1:
                return False
            g, s, c = next(iter(neg))
            h, t, d = next(iter(pos))
            return c == d and ((g == h and s < t)
                               or (g == 0 and h in (1, 2) and s == t))
        if frozenset(clause) in negative:
            return True
        if len(neg) == 1:
            g, t, c = next(iter(neg))
            return ((g == 0 and c not in CORE and len(t) == 5 and len(t | D) <= 9)
                    or (case != 2 and g == 1 and t == second))
        if {g for g, t, c in neg} == {0} and len({t for g, t, c in neg}) == 1:
            t = next(iter(neg))[1]
            return len(neg) > {5: 1, size-1: 3, 9: 4}.get(len(t), 6)
        if len(neg) == 5:
            # An empty intersection with four names leaves at most three
            # of them in the corresponding union on this eight-set.
            for g, t, c in neg:
                if (g in (3, 4) and len(t) == 8 and
                        neg - {(g, t, c)} == {(g-2, t, d) for d in REAL-{c}}):
                    return True
            return False
        if len(neg) != 2:
            return False
        (g, s, c), (h, t, d) = sorted(neg)
        if s & t:
            return False
        if c == d and c in REAL:
            if (g, h) in ((0, 0), (0, 1), (0, 2), (1, 2), (3, 4)):
                return True
        if case >= 3 and g == h == 0 and c >= 4 and d >= 4:
            return len(s) == len(t) == 5 and len(s & H) == len(t & H) == 2
        return (case == 4 and g == 0 and len(s) == 5 and len(s & H) == 2
                and c >= 4 and h in (3, 4) and d == 4 and len(t) == 4 and len(t & H) == 1)
    return legal


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for branch in range(1, 5):
        verify('two-fourteen-' + str(branch), inputs(branch))

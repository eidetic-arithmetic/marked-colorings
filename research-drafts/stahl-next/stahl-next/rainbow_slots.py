"""Generate the inputs for the singleton group. See rainbow-slots.md."""
from functools import cache
from itertools import combinations, product
from local_thirteen import verify


def inputs():
    groups = [range(4), range(4, 8), range(8, 12), [12]]
    points, marks = range(13), range(5)
    names, clauses = {}, []

    def var(*key):
        return names.setdefault(key, len(names)+1)

    def add(*clause):
        clauses.append(clause)

    @cache
    def both(a, b):
        w = var('both', a, b)
        add(-w, a)
        add(-w, b)
        add(w, -a, -b)
        return w

    def earlier(x, y):
        return var('order', x, y) if x < y else -var('order', y, x)

    def edge(x, y):
        return var('edge', min(x, y), max(x, y))

    def prev(x, y):
        return var('prev', x, y)

    def tag(x, i):
        return var('mark', x, i)

    # Orient the ordinary adjacencies toward earlier elements.
    for x, y in combinations(points, 2):
        a, b, e = prev(x, y), prev(y, x), edge(x, y)
        add(-a, e)
        add(-b, e)
        add(a, b, -e)
        add(-a, earlier(y, x))
        add(-b, earlier(x, y))
        if x//4 == y//4:
            add(b)
    for x, y, z in combinations(points, 3):
        for d in (1, -1):
            add(d*earlier(x, y), d*earlier(y, z), d*earlier(z, x))

    for x in points:
        other = [tag(x, i) for i in marks]
        other += [prev(x, y) for y in points if x//4 != y//4]
        for subset in combinations(other, 4-x%4):
            add(*(-v for v in subset))

    # Order the three large groups by first appearance and the columns
    # of mark incidences in descending lexicographic order.
    add(earlier(0, 4))
    add(earlier(4, 8))
    for i in range(4):
        ahead = []
        for x in points:
            a, b = tag(x, i), tag(x, i+1)
            add(a, -b, *ahead)
            ahead.append(both(a, -b))

    for i in marks:
        take = [var('take', i, x) for x in points]
        for x in points:
            blocked = [tag(x, i)]
            blocked += [both(take[y], prev(x, y)) for y in points if x != y]
            for v in blocked:
                add(-take[x], -v)
            add(take[x], *blocked)
        add(-take[12])

    @cache
    def independent(row):
        w = var('independent', row)
        add(w, *(edge(x, y) for x, y in combinations(row, 2)))
        return w

    @cache
    def three(x, y, z):
        w = var('three', x, y, z)
        for t in (x, y, z):
            add(-w, t)
        return w

    @cache
    def forest(row, cols):
        # Independent, no point with two retained marks, no mark
        # on three vertices. Here cols is a tuple of retained marks.
        w = var('forest', row, cols)
        bad = [both(tag(x, i), tag(x, j)) for x in row if x%4 <= 1
               for i, j in combinations(cols, 2)]
        bad += [three(*(tag(x, i) for x in t)) for i in cols
                for t in combinations([x for x in row if x%4 < 3], 3)]
        add(w, -independent(row), *bad)
        return w

    for row in product(*groups):
        for i in marks:
            add(-independent(row), *(tag(x, j) for x in row for j in marks if j != i))
            same = var('same', i)
            for j in marks:
                if j != i:
                    cols = tuple(t for t in marks if t != i and t != j)
                    add(-same, -forest(row, cols))
            cols = tuple(t for t in marks if t != i)
            for other in product(*(tuple(x for x in g if x not in row) for g in groups[:3])):
                add(same, -independent(row), *(tag(x, i) for x in row), -forest(other, cols))
    return clauses


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    legal = {frozenset(c) for c in inputs()}
    verify('rainbow-slots', lambda c: frozenset(c) in legal)

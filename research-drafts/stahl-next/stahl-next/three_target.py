"""Finite three-cube lemma in Three-Target.md. Python 3.10+, no dependencies."""

from itertools import combinations, product


vertices = range(8)
axes = (1, 2, 4)
edges = [(u, u ^ i) for u in vertices for i in axes if not u & i]
squares = [
    frozenset((u, u ^ i, u ^ j, u ^ i ^ j))
    for i, j in combinations(axes, 2)
    for u in vertices
    if not u & (i | j)
]
sides = [frozenset(e for e in edges if set(e) <= q) for q in squares]
targets = frozenset(squares)
planes = {
    (u, v): next(q for q in squares if {u, v} <= q)
    for u, v in product(vertices, repeat=2)
    if (u ^ v).bit_count() == 2
}


def covers(word, long):
    """Try to assign each target square to one input square."""
    choices = []
    for q, boundary in zip(squares, sides):
        if len({word[v] for v in q}) == 4:
            continue
        active = boundary.intersection(long)
        if len(active) == 3:
            # A triangle and a stay. The used long side touches the stay,
            # is unmediated and forces the other two long sides mediated.
            stay, = boundary - active
            choices.append([
                ({long[e]}, {e}, active - {e})
                for e in active if set(e).intersection(stay)
            ])
        else:
            available = {long[e] for e in active}
            capacity = 2 if len(active) == 4 else 1
            choices.append([
                (set(c), set(), set())
                for count in range(1, capacity + 1)
                for c in combinations(available, count)
            ])

    def search(todo, remaining, mediated, unmediated):
        if not todo:
            return True
        first = next(iter(todo))
        for i in remaining:
            for batch, must_be_unmediated, must_be_mediated in choices[i]:
                if first in batch and batch <= todo:
                    if mediated & must_be_unmediated or unmediated & must_be_mediated:
                        continue
                    if search(todo - batch, remaining - {i},
                              mediated | must_be_mediated,
                              unmediated | must_be_unmediated):
                        return True
        return False

    return search(targets, set(range(len(choices))), set(), set())


def verify():
    short_enough = six_planes = 0
    for tail in product(vertices, repeat=7):
        word = (0,) + tail
        long = {}
        for u, v in edges:
            a, b = word[u], word[v]
            if a ^ b == 7:
                break
            if (a, b) in planes:
                long[u, v] = planes[a, b]
        else:
            short_enough += 1
            if len(set(long.values())) == 6:
                six_planes += 1
                if covers(word, long):
                    raise ValueError(word)
    print('All steps of length at most two', short_enough)
    print('All six planes present', six_planes)
    print('Covers', 0)


if __name__ == '__main__':
    verify()

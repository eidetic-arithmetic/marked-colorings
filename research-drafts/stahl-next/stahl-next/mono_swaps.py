"""Finite check for Monochrome-Swaps.md. No external dependencies."""
from collections import defaultdict
from itertools import product
from math import comb, prod


def vectors(total):
    for a in range(total+1):
        for b in range(total-a+1):
            yield a, b, total-a-b


def volume(n, b):
    return prod(comb(x, y) for x, y in zip(n, b))


def delta(index, amount=1):
    return tuple(amount * (j == index) for j in range(3))


def add(*vectors):
    return tuple(map(sum, zip(*vectors)))


def base(vertex):
    i, b, s = vertex
    return prod(comb(x+y, x) for j, (x, y) in enumerate(zip(b, s)) if i != j)


one = (1, 1, 1)
minus_one = (-1, -1, -1)
vertices = {
    (i, b, add(s, one))
    for i, b, s in product(range(3), vectors(5), vectors(4))
    if b[i] and base((i, b, add(s, one))) < 90
}
edges = defaultdict(list)


def record(x, y, c, d, move):
    if y not in vertices:
        return
    c, d = max(c, base(x)), max(d, base(y))
    if x == y or c+d < 90:
        edges[x].append((y, c, d, move))


for x in vertices:
    i, b, s = x
    y = i, add(s, minus_one, delta(i)), add(b, one, delta(i, -1))
    record(x, y, 0, 0, None)
    for j in range(3):
        if i == j:
            continue
        for u in range(2, b[i]+1):
            for v in range(1, s[i]):
                p = add(b, delta(i, -u))
                q = add(s, minus_one, delta(i, -v))
                sizes = add(p, q, one)
                y = j, add(q, delta(j, v+1)), add(p, one, delta(j, u-1))
                c = comb(u+v, u)*volume(sizes, p)
                d = comb(u+v, v+1)*volume(sizes, q)
                record(x, y, c, d, (u, v))


def visit(path, cost, start, incoming):
    """cost counts the finished internal vertices of this simple path."""
    for y, a, b, move in edges[path[-1]]:
        if y < path[0]:
            continue
        if len(path) == 1:
            if y != path[0]:
                visit(path+[y], 0, a, b)
            continue
        paid = cost + max(incoming, a)
        if y == path[0]:
            if len(path) % 2:
                assert paid + max(start, b) >= 90, path
        elif y not in path and paid+start+b < 90:
            visit(path+[y], paid, start, b)


def check():
    loops = junctions = 0
    for x in sorted(vertices):
        visit([x], 0, 0, 0)
        if not any(y == x for y, *_ in edges[x]):
            continue
        loops += 1
        i, b, s = x
        assert s == add(b, one, delta(i, -1))
        assert comb(2*b[i], b[i])*base(x) >= 180
        transfers = [(a, d, move) for y, a, d, move in edges[x] if y != x]
        if transfers:
            junctions += 1
            assert b[i] == 5
            assert set(transfers) == {(60, 6, (2, 4)), (6, 60, (5, 1))}
    print('states', len(vertices), 'directed edges', sum(map(len, edges.values())))
    print('loops', loops, 'loop states with transfers', junctions)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()

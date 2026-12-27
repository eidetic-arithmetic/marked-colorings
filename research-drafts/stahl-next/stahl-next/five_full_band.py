"""Finite checks in Five-Full-Band.md. Standard library only."""

from collections import defaultdict
from itertools import product

STATES = 'Rb LRQ RQ+ RQ RPQ- RPQ PQ LRW RW+ RW RPW- RPW PW RPQWj'.split()
DIRECTIONS = """
-0---113---222
2--22123322222
------13-2222-
-0---113332322
-0-----333-33-
33-3--1333233-
3033-3-3332333
1111111--11211
-1-1111-----2-
-0011113---111
-000-003------
00011110-3--2-
0000111303-0-0
00-0--13-3--2-
""".split()

# A local state is (string, movement bit). A pair has order x, -x.
def mark(a):
    return a[0][-1] if a[0][-1] in '+-bj' else '0'


def reading(a):
    return set(a[0]).difference('+-bj')


def offset(a):
    return len(reading(a)) - 2 + {'+': 1, '-': -1, 'b': 1, 'j': -1, '0': 0}[mark(a)]


def possible(a, b, test):
    h = len(reading(a) ^ reading(b))
    u, v = mark(a), mark(b)
    p, q = a[1], b[1]
    cost = (u != '0') + (v != '0')
    dual = {u, v} in ({'+', '-'}, {'b', 'j'})
    if test == 'opposite':
        return h - (0 if dual and p == q else cost) >= 1
    if test == 'cross':
        if dual and not (p or q):
            return h
        return h - cost + 2 * (p + q)
    assert test == 'step'
    if dual and h == 3:
        return False  # propagation of two different names
    if p and q and {u, v} in ({'+', 'j'}, {'-', 'b'}):
        return False  # one departure or one arrival in both pools
    if u == v and not (p or q):
        cost = 0
    return h + cost - 2 * (p + q) <= 1 - abs(offset(a) + offset(b) - 1)


def clean_zero(a, b, c, d):
    # a = d clean, edges a -> c and d -> b
    if mark(a) != '0' or mark(d) != '0':
        return True
    assert a == d
    if offset(a) == 0:
        return any(t == ('RPQWj', 1) for t in (b, c)) or not (
            (reading(b) & reading(c)) - reading(a))
    return any(t == ('Rb', 1) for t in (b, c)) or not (
        reading(a) - (reading(b) | reading(c)))


def transition(x, y):
    (a, b), (c, d) = x, y
    if not (possible(a, c, 'step') and possible(b, d, 'step')):
        return False
    i, j = possible(a, d, 'cross'), possible(b, c, 'cross')
    return (min(i, j) >= 0 and i + j > 0
            and (i or clean_zero(a, b, c, d))
            and (j or clean_zero(b, a, d, c)))


def same_letter(x):
    a, b = x
    return {mark(a), mark(b)} == {'+', '-'} and len(reading(a) ^ reading(b)) == 1


def shape(x):
    return tuple(a[0] for a in x)


def direction(x):
    i, j = (STATES.index(s) for s in shape(x))
    return int(DIRECTIONS[i][j])


def symmetries(x, y):
    return {(x, y), (y, x), (x[::-1], y[::-1]), (y[::-1], x[::-1])}


def check_i(x, y, out, adj):
    # Third vertex on the side of x. The side of y is forced equal to y.
    for e, g in out[y]:
        if (shape((e, g)) not in adj[shape(x)] or e == ('RPQ-', 1)
                or e == ('RPW-', 1) or g == ('RQ+', 1) or g == ('RW+', 1)):
            continue
        if reading(e) - reading(y[0]) <= {'Q'} and reading(y[1]) - reading(g) <= {'Q'}:
            assert direction((e, g)) == 2 or shape((e, g)) in (shape(x), shape(y))


def check_j(x, y, out, adj, starts):
    (a, b), (c, d) = x, y
    assert b == c and mark(b) == '0' and a[1] == 1
    assert (mark(d) == mark(a)) == (d == a)
    assert possible(b, c, 'cross') == 0
    u = direction(x)
    for switched in (False, True):
        source = x if switched else ((a[0], 0), b)
        for z in out[source]:
            if shape(z) not in adj[shape(y)]:
                continue
            e, g = z
            if not switched:
                if e != source[0]:
                    continue
            else:
                if a == d and g != d:
                    continue
                if mark(a) == 'b':
                    if not (reading(e) - reading(a) <= reading(c) - reading(a)
                            and reading(b) - reading(g) <= reading(b) - reading(d)):
                        continue
                else:
                    if not (reading(a) - reading(e) <= reading(a) - reading(c)
                            and reading(g) - reading(b) <= reading(d) - reading(b)):
                        continue
            if a == d:
                assert shape(z) == shape(y if switched else x)
            elif (direction(z) - u) % 4 == 2:
                assert (shape(x), shape(z)) in starts
            else:
                assert direction(z) == (u + 1) % 4 or shape(z) == shape(x)


def main():
    states = [(s, p) for s in STATES for p in range(1 + (s[-1] in '+-bj'))]
    pre = [(a, b) for a, b in product(states, repeat=2) if possible(a, b, 'opposite')]
    for f in 'QW':
        u, v = 'RP' + f, 'R' + f
        x = ((u + '-', 0), (v + '+', 0))
        assert {y for y in pre if transition(x, y)} == {
            x, ((u + '-', 1), (v + '+', 1)),
            ((u, 0), ('Rb', 1)), (('RPQWj', 1), (v, 0)),
            (('RPQWj', 1), ('Rb', 1))}
    pairs = [x for x in pre if not same_letter(x)]
    out, adj = defaultdict(list), defaultdict(set)
    half = set()
    for x in pairs:
        assert (direction(x) - direction(x[::-1])) % 4 == 2
        for y in pairs:
            if transition(x, y):
                out[x].append(y)
                adj[shape(x)].add(shape(y))
                if (direction(x) - direction(y)) % 4 == 2:
                    half.add((x, y))
    i = ((('RQ', 0), ('RPW', 0)), (('RW+', 1), ('RPQ-', 1)))
    check_i(*i, out, adj)
    js = [(x, y) for x, y in half if mark(x[0]) in 'bj' and x[1] == y[0]]
    starts = {(shape(x), shape(y)) for x, y in js if x[0] != y[1]}
    assert all((v[::-1], u[::-1]) not in starts for u, v in starts)
    assert half == symmetries(*i).union(*(symmetries(x, y) for x, y in js))
    for x, y in js:
        check_j(x, y, out, adj, starts)
    print(len(pre), 'initial pairs,', len(pairs), 'remaining pairs,',
          sum(map(len, out.values())), 'transitions,', len(half), 'half-turns,',
          len(js), 'normalized J cases')


if __name__ == '__main__':
    main()

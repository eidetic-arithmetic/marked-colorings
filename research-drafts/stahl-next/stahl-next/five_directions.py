"""Check the four directions in Five-Directions.md. Standard library only."""

from functools import lru_cache
from itertools import product

READINGS = 'R LRQ RQ RPQ PQ LRW RW RPW PW'.split()
ERRORS = ('0b', '0', '0+', '0-', '0', '0', '0+', '0-', '0')
SIGN = {'0': 0, 'b': 1, '+': 1, '-': -1}
TABLE = (
    '-00103222',
    '2-2102222',
    '20-102222',
    '333-03322',
    '2222-2222',
    '10010-111',
    '000103-11',
    '0000033-2',
    '00000330-',
)


@lru_cache(None)
def distance(i, j):
    return len(set(READINGS[i]) ^ set(READINGS[j]))


def offset(a):
    i, mark, _ = a
    return len(READINGS[i]) - 2 + SIGN[mark]


def states():
    for i, marks in enumerate(ERRORS):
        for mark in marks:
            yield i, mark, 0
            if mark != '0':
                yield i, mark, 1


def opposite(a, b):
    i, u, p = a
    j, v, q = b
    h = distance(i, j)
    # A shared error can cancel both penalties at an opposite pair.
    if {u, v} == {'+', '-'}:
        if h == 1:
            return False   # propagation with the same final letter
        if p == q:
            return h >= 1
    return h - (u != '0') - (v != '0') >= 1


def cross(a, b):
    i, u, p = a
    j, v, q = b
    h = distance(i, j)
    upper = h + 2 * (p + q) - (u != '0') - (v != '0')
    if not (p or q) and {u, v} == {'+', '-'}:
        upper = h
    return upper >= 1


def step(a, b):
    i, u, p = a
    j, v, q = b
    h = distance(i, j)
    if {u, v} == {'+', '-'} and h == 3:
        return False   # propagation with different final letters
    lower = h - 2 * (p + q) + (u != '0') + (v != '0')
    if not (p or q) and u == v:
        lower = h
    return lower <= 1 - abs(offset(a) + offset(b) - 1)


def main():
    pairs = [(a, b) for a, b in product(states(), repeat=2) if opposite(a, b)]
    for a, b in pairs:
        i, j = a[0], b[0]
        assert (int(TABLE[i][j]) - int(TABLE[j][i])) % 4 == 2
    images = set()
    count = 0
    for (a, b), (c, d) in product(pairs, repeat=2):
        if step(a, c) and step(b, d) and cross(a, d) and cross(b, c):
            i, j, k, l = (s[0] for s in (a, b, c, d))
            assert (int(TABLE[i][j]) - int(TABLE[k][l])) % 4 != 2
            images.add((i, j, k, l))
            count += 1
    print(len(pairs), 'pairs,', count, 'transitions,', len(images), 'images')


if __name__ == '__main__':
    main()

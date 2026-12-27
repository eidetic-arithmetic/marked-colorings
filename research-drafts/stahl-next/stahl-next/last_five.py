"""Check the eight readings of Last-Five-Bound.md, including r = 3."""

from itertools import product

READINGS = 'LRQ RQ RPQ PQ LRW RW RPW PW'.split()
SIGNS = [(0,), (0, 1), (0, -1), (0,)] * 2
TABLE = (
    '-0000000',
    '2-000100',
    '22-31110',
    '221-0100',
    '2232-300',
    '23331-00',
    '223222-0',
    '2222222-',
)


def offset(a):
    i, sign = a
    return len(READINGS[i]) - 2 + sign


def distance(a, b):
    return len(set(READINGS[a[0]]) ^ set(READINGS[b[0]]))


def opposite(a, b):
    return distance(a, b) >= 1 + abs(a[1]) + abs(b[1])


def step(a, b):
    h = distance(a, b)
    if a[1] * b[1] == -1 and h == 3:
        return False
    return h <= 1 - abs(offset(a) + offset(b) - 1) + abs(a[1]) + abs(b[1])


def cross(a, d, b, c):
    if a != d or a[1]:
        return True
    # Clean equal starts at a,d have targets c,b.
    h, k, l = (set(READINGS[t[0]]) for t in (a, b, c))
    if len(h) == 2:
        return not (k & l) - h
    return not h - (k | l)


def main():
    states = [(i, sign) for i, row in enumerate(SIGNS) for sign in row]
    pairs = [(a, b) for a, b in product(states, repeat=2) if opposite(a, b)]
    for a, b in pairs:
        i, j = a[0], b[0]
        assert (int(TABLE[i][j]) - int(TABLE[j][i])) % 4 == 2

    transitions = set()
    for (a, b), (c, d) in product(pairs, repeat=2):
        if step(a, c) and step(b, d) and cross(a, d, b, c) and cross(b, c, a, d):
            i, j, k, l = (s[0] for s in (a, b, c, d))
            assert (int(TABLE[i][j]) - int(TABLE[k][l])) % 4 != 2
            transitions.add((i, j, k, l))
    print(len(pairs), 'opposite pairs,', len(transitions), 'reading transitions')


if __name__ == '__main__':
    main()

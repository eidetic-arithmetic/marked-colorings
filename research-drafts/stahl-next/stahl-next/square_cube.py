"""Replay the incident-square theorem in square-cube.md."""
from itertools import combinations
from local_thirteen import verify

PATTERNS = {
    'vertex': [(0, 1, 0), (0, 2, 1), (0, 4, 2)],
    'across': [(0, 1, 0), (0, 2, 1), (1, 3, 2), (2, 3, 0)],
    'corner': [(0, 1, 0), (0, 2, 1), (1, 3, 2), (2, 3, 2)],
}


def faces():
    for v in range(64):
        bits = [1 << j for j in range(6) if not v >> j & 1]
        for i in bits:
            yield frozenset((v, v+i))
        for i, j in combinations(bits, 2):
            yield frozenset((v, v+i, v+j, v+i+j))


def inputs(branch):
    rows = [frozenset([v]) for v in range(64)] + list(faces())
    assert len(set(rows)) == len(rows) == 64+192+240
    units = {7*v+c+1 for i, j, c in PATTERNS[branch] for v in (i, j)}
    units.update(-(7*v+7) for v in range(60, 64))

    def read(literal):
        a, c = divmod(abs(literal)-1, 7)
        return rows[a], c

    def valid(clause):
        if len(clause) == 1:
            return clause[0] in units
        pos = [read(x) for x in clause if x > 0]
        neg = [read(x) for x in clause if x < 0]
        if not neg:
            return len(pos) == 7 and len({s for s, c in pos}) == 1 and len(pos[0][0]) == 2
        if pos:
            if len(pos) != 1 or len(neg) != 1:
                return False
            (s, c), (t, d) = neg[0], pos[0]
            return c == d and ((len(s) == 2 and len(t) == 1 and t < s)
                               or (len(s) == 1 and len(t) == 4 and s < t))
        if len(neg) == 2:
            (s, c), (t, d) = neg
            return (c == d and c < 6 and len(s) == len(t) == 1
                    and sum(s)+sum(t) == 63)
        if len({s for s, c in neg}) != 1:
            return False
        size = len(neg[0][0])
        return ((size == 4 and len(neg) >= 4)
                or (size == 1 and branch != 'vertex' and len(neg) >= 3))

    return valid


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for mode in PATTERNS:
        verify('cube-'+mode, inputs(mode))

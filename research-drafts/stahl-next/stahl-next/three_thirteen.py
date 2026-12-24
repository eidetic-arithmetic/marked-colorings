"""Replay the two rainbow cases for three marks on thirteen points."""
from itertools import combinations
from local_thirteen import verify

U = frozenset(range(10))


def subsets(k):
    return list(map(frozenset, combinations(range(10), k)))


def inputs(mode):
    five, four, three = subsets(5), subsets(4), subsets(3)
    roles = ([('f', s) for s in five] + [('L', a) for a in four]
             + [('T', b) for b in three] + [('eight', p) for p in subsets(2)]
             + [('ball', s) for s in five])
    rows = dict(enumerate(roles))
    rows.update(enumerate((('R', a) for a in four), 1300))
    rows.update(enumerate((('Z', b) for b in three), 1600))
    if mode == 'top':
        chosen = [set(range(6)) - {j} for j in (3, 4, 5)]
    else:
        assert mode == 'star'
        chosen = [set(range(4)) | {j} for j in (4, 5, 6)]
    units = {4 * five.index(s) + c + 1 for c, s in enumerate(chosen)}

    def read(literal):
        number, c = divmod(abs(literal) - 1, 4)
        tag, s = rows[number]
        assert c < 3 or tag not in ('R', 'Z')
        return tag, s, c

    def implies(a, b):
        u, s, c = a
        v, t, d = b
        if c != d:
            return False
        if u == 'f':
            if v == 'ball':
                return len(s & t) >= 4
            return v in ('L', 'T', 'eight') and not s & t
        if (u, v) == ('L', 'T'):
            return t <= s
        if (u, v) == ('T', 'Z'):
            return s == t
        return (u, v) == ('R', 'Z') and not s & t

    def legal(clause):
        if len(clause) == 1:
            return clause[0] in units
        pos = [read(x) for x in clause if x > 0]
        neg = [read(x) for x in clause if x < 0]
        if not neg:
            return len(pos) == 4 and {u for u, s, c in pos} == {'f'} and len(
                {s for u, s, c in pos}) == 1
        if len(pos) == len(neg) == 1:
            return implies(neg[0], pos[0])

        # Collect the colors asserted simultaneously by the negative premises.
        groups = {}
        for tag, s, c in neg:
            groups.setdefault((tag, s), set()).add(c)
        if pos:
            if len(pos) != 1 or pos[0][0] != 'R':
                return False
            _, a, c = pos[0]
            return any(tag == 'Z' and not a & b and names == {0, 1, 2}
                       and names - {c} <= groups.get(('L', a), set())
                       for (tag, b), names in groups.items())
        if len(groups) == 1:
            (tag, s), names = next(iter(groups.items()))
            caps = {'f': 1, 'L': 2 if mode == 'star' else 3,
                    'T': 3, 'eight': 3, 'ball': 3}
            return tag in caps and len(names) > caps[tag]
        if len(neg) == 2:
            (u, s, c), (v, t, d) = sorted(neg)
            if c != d or c == 3:
                return False
            if u == v and u in ('f', 'R'):
                return not s & t
            return (u, v) == ('L', 'R') and s == t

        # A common triple on disjoint traces, or equality along a path.
        if not all(tag in ('L', 'T') for tag, s in groups):
            return False
        names = {0, 1, 2}.intersection(*groups.values())
        left = [s for tag, s in groups if tag == 'L']
        right = [s for tag, s in groups if tag == 'T']
        if len(names) == 3:
            return any(not a & b for a in left for b in right)
        if len(names) != 2:
            return False
        for start in left:
            reached = {start}
            for _ in range(len(left)):
                for b in right:
                    if any(not a & b for a in reached):
                        reached.update(a for a in left if not a & b)
            if any(not start & a for a in reached):
                return True
        return False

    return legal


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for branch in ('top', 'star'):
        verify('three-' + branch, inputs(branch))

"""Verify the two finite palette obstructions in local-thirteen.md."""
from itertools import combinations
from math import comb
from pathlib import Path
import gzip
import lzma

NAMES = 14
GROUND = frozenset(range(11))


def subsets(r):
    return list(map(frozenset, combinations(range(11), r)))


def shadow(g):
    """Kruskal--Katona from six-sets down to triples."""
    total = 0
    for i in range(6, 0, -1):
        if not g:
            break
        j = i
        while comb(j + 1, i) <= g:
            j += 1
        g -= comb(j, i)
        if i >= 3:
            total += comb(j, i - 3)
    assert g == 0
    return total


def inputs(mode):
    """For each row record exactly which five-sets it observes."""
    five = subsets(5)
    rows = [frozenset([s]) for s in five]
    limits = [1] * len(five)
    for k in ([8] if mode == 'top' else [8, 6]):
        rows.extend(frozenset(s for s in five if s <= t) for t in subsets(k))
        limits.extend([3 if k == 8 else 2] * comb(11, k))
    rows.extend(frozenset(s for s in five if len(s & t) >= 4) for t in five)
    limits.extend([3] * len(five))
    seven = dict(enumerate(subsets(7), start=len(rows)))
    rows.extend(frozenset(s for s in five if s <= t) for t in seven.values())
    limits.extend([3] * len(seven))
    if mode == 'top':
        chosen = [set(range(6)) - {i} for i in (3, 4, 5)] + [set(range(6, 11))]
    else:
        assert mode == 'star'
        chosen = [set(range(4)) | {i} for i in (4, 5, 6)]
    units = {NAMES * five.index(s) + i + 1 for i, s in enumerate(chosen)}

    def valid(clause):
        def decode(l):
            assert 1 <= abs(l) <= NAMES * len(rows)
            return divmod(abs(l) - 1, NAMES)
        pos = [decode(l) for l in clause if l > 0]
        neg = [decode(l) for l in clause if l < 0]
        if len(clause) == 1:
            return clause[0] in units
        if not neg:
            return (len(pos) == NAMES and len({r for r, c in pos}) == 1
                    and pos[0][0] < len(five))
        if pos:
            if len(pos) != 1 or len(neg) != 1:
                return False
            (i, c), (j, d) = neg[0], pos[0]
            return i < len(five) and c == d and five[i] in rows[j]
        row_ids = {r for r, c in neg}
        if len(row_ids) == 1:
            return len(neg) > limits[neg[0][0]]
        if len(row_ids) != 2:
            return False
        i, j = sorted(row_ids)
        left = {c for r, c in neg if r == i}
        right = {c for r, c in neg if r == j}
        if j < len(five):
            return not five[i] & five[j] and bool(left & right)
        return (i in seven and j in seven and seven[i] | seven[j] == GROUND
                and len(left & right) >= 3)
    return valid


def verify(mode, legal):
    path = Path(__file__).with_name('local-certificates') / (mode + '.txt.xz')
    opener = lzma.open
    if not path.exists():
        path = path.with_suffix('.gz')
        opener = gzip.open
    clauses = [None]  # one-based references
    base = 0
    with opener(path, 'rt') as proof:
        for line in proof:
            fields = list(map(int, line.split()))
            split = fields.index(0)
            c, hints = tuple(fields[:split]), fields[split+1:]
            assert len(set(c)) == len(c)
            if not hints:
                assert legal(c), c
                base += 1
            else:
                # Negate the new clause. Every indicated previous clause
                # must force a literal until the final one is false.
                false = set(c)
                assert not any(-l in false for l in c)
                for step, index in enumerate(hints):
                    assert 0 < index < len(clauses)
                    rest = [l for l in clauses[index] if l not in false]
                    if step == len(hints) - 1:
                        assert not rest
                    else:
                        assert len(rest) == 1 and -rest[0] not in false
                        false.add(-rest[0])
            clauses.append(c)
    assert clauses[-1] == ()
    print(mode, base, 'inputs,', len(clauses)-1-base, 'additions, empty clause')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert min(15 * shadow(g) - 7 * g for g in range(1, 211)) == 293
    assert (15 * 3 * comb(11, 8) - 7 * comb(11, 5)) // 293 == NAMES
    for branch in ('top', 'star'):
        verify(branch, inputs(branch))

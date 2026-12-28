"""Small independent checks for the two insertions in Fifteen-Repairs.md."""

from itertools import combinations, combinations_with_replacement
from math import comb


def short():
    sites = list(map(frozenset, combinations(range(15), 5)))
    off = [frozenset(map(int, s)) for s in ("01234", "01235", "01678")]
    center = [s for s in sites if 14 in s and all(s & t for t in off)]
    family = off + center
    assert len(center) == 718 and comb(14, 4) - len(family) == 280
    assert max(sum(i in s for s in family) for i in range(14)) < len(center)
    assert len(set.intersection(*map(set, off))) == 2
    assert all(s & t for s, t in combinations(family, 2))
    assert all(any(not (s & t) for t in family) for s in set(sites) - set(family))
    assert len(center) > 2 * comb(12, 3) + comb(12, 2)  # maximum triangle degree
    assert 3 + 3 * 23 + 7 * 7 < comb(10, 5) // 2
    print("Maximal family, charge, common points", len(family), 1001-len(family), 2)


def pair_graphs(m):
    # Components are paths, doubled edges or cycles. At most two vertices
    # have degree two, so only cycles of length two are possible.
    for double in range(2):
        for threes in range(2):
            for twos in range(3):
                if 2 * (double + threes) + twos > 2:
                    continue
                ones = m - 2*double - 3*threes - 2*twos
                if ones < 0:
                    continue
                pairs = [3, 3] if double else []
                point = 2 * double
                for length in [3]*threes + [2]*twos + [1]*ones:
                    pairs.extend(3 << (point + i) for i in range(length))
                    point += length + 1
                assert point <= 12 and len(pairs) == m and max(pairs) < 1 << 12
                yield tuple(pairs)


def mask(indices):
    return sum(1 << i for i in indices)


def edges(row):
    return tuple(mask(pair) for pair in combinations([i for i in range(13) if row >> i & 1], 2))


def match(rows, used, misses):
    if not rows:
        return True
    current, *rest = rows
    for edge in current:
        if not edge & used and match([r for r in rest if edge not in r], used | edge, misses):
            return True
    return misses > 0 and match(rest, used, misses - 1)


def keep():
    # Point 12 may be matched, and may occur in either triple. It cannot be
    # deleted. Every triple is tried without any quotient by graph symmetry.
    triples = tuple(map(mask, combinations(range(13), 3)))
    all_edges = {r: edges(r) for r in triples}
    for m in (4, 5, 6):
        graphs = tuple(pair_graphs(m))
        assert len(set(graphs)) == len(graphs) == 5
        checked = 0
        for pairs in graphs:
            for tail in combinations_with_replacement(triples, 6-m):
                rows = pairs + tail
                witnesses = [(e,) for e in pairs] + [all_edges[r] for r in tail]
                for i in range(12):
                    remain = [e for r, e in zip(rows, witnesses) if not r >> i & 1]
                    if match(remain, 1 << i, 1):
                        break
                else:
                    raise AssertionError(rows)
                checked += 1
        assert checked == len(graphs) * comb(len(triples) + (6-m) - 1, 6-m)
        print("Pairs, graphs, tests", m, len(graphs), checked)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    short()
    keep()

"""Check the arm construction and the conditional maximum calculation.

Large examples use the eight intervals and a binary linear family of
words.  Pair differences are words, so minimum weight checks every pair.
The full vertex list is never materialized.
"""

from collections import Counter
from itertools import combinations, product
from random import Random


def sorted_example(t, even):
    """Independently reconstruct the two relevant sorted arms."""
    s = 2 * t + 1
    k = s + even
    n = 2 * k + 3
    root = set(range(s))
    if even:
        root.add(2 * s + 4)

    def path(i):
        blocks = {(i + 2 * a) % s for a in range(t)}
        terminal = blocks | {a + s for a in blocks}
        if i == 0:
            if even:
                terminal.update([2 * s + 2, 2 * s + 4])
            else:
                terminal.add(2 * s)
        elif even:
            terminal.update([2 * s + 1, 2 * s + 3])
        else:
            terminal.add(2 * s + 2)
        first, last, seed = (i - 1) % s, (i + 1) % s, i + s
        remove = [first] + sorted(root - terminal - {first, last}) + [last]
        add = [seed] + sorted(terminal - root - {seed})
        sites = [root]
        for d, e in zip(remove, add, strict=True):
            sites.append((sites[-1] - {d}) | {e})
        assert sites[-1] == terminal
        return sites

    a, b = path(0), path(s - 1)
    extra = (a[t] | a[t - 1]) - {1}
    walk = [extra] + list(reversed(a[:t])) + b[1:]
    assert len(walk) == k + 1 and not walk[0] & walk[-1]
    rows = list(walk)
    unions = [v | w for v, w in zip(walk, walk[1:])]
    allowed = [v | w for arm in (a, b) for v, w in zip(arm, arm[1:])]
    for u in unions:
        assert len(u) == k + 1 and u in allowed
        rows.append(set(range(n)) - u)
    assert all(sum(p in r for r in rows) == k for p in range(n))


def words(s, p, radius):
    # These concrete witnesses use a fixed seed. The existence proof
    # in the text has a separate deterministic greedy construction.
    rng = Random(3198 + p)
    for _ in range(100):
        table = [0]
        for _ in range((s - 1).bit_length()):
            vector = rng.getrandbits(p)
            table.extend([a ^ vector for a in table])
        minimum = min(x.bit_count() for x in table[1:])
        if minimum > radius:
            return table[:s], minimum
    raise AssertionError("No witness among the sampled words")


def schedule(h, t):
    k, s = h * t, 2 * t + 1
    T = k // 100
    p = T // 2
    roots = [(i + 1) * k // s - i * k // s for i in range(s)]
    assert sum(roots) == k and 1 <= min(roots) <= max(roots) < h

    total = [0]
    for count in roots * 2:
        total.append(total[-1] + count)

    def nr(i, length):
        i %= s
        return total[i + length] - total[i]

    intervals = [(i * s // 8, (i + 1) * s // 8) for i in range(8)]
    for a, b in intervals:
        assert (b - a) * (h - 1) - nr(a, b - a) >= 2 * p
    code, sep = words(s, p, T // 20)
    assert len(code) == len(set(code)) == s and max(code) < 1 << p
    assert 20 * (p - 4) > T and 20 * sep > T
    length = 0
    chosen = Counter()
    for i in range(s):
        # Disjoint windows start at i+t and i+t+1. Their common blocks
        # start at i+t+1. At least one supplies a second root point.
        assert nr(i + t + 1, t - 1) > t - 1
        r = k - nr(i, t)
        assert k // 2 - 1 <= r <= k // 2 + h and r - t - 1 > 6 * T + 2 * h
        length += r
        _, slot = min(
            ((a - i) % s, j)
            for j, (a, b) in enumerate(intervals)
            if 0 < (a - i) % s and (a - i) % s + b - a < t
        )
        chosen[slot] += 1
        # The guard positions fit between both end segments. The last
        # two boundary blocks' exterior points can all be taken early.
        first = h - roots[i] - 1 + h - roots[(i + t - 1) % s] - 1
        assert p + first <= 3 * T and 3 * T + t <= r - 3 * T
        assert r - ((k // 2) - 2 * T) < 3 * T
        assert ((k // 2) - T) <= r - (T + 1) // 2
    assert length == k * (t + 1)
    assert len(chosen) == 8
    # Test the estimates at the largest integral defect in the range.
    d = (t - 1) // 10000
    alpha = max(0, (d - 1) // (h - 1))
    outside = (2 * k + h) * alpha // k
    assert outside == 2 * alpha and (2 * h + 5) * outside < T
    assert 20 * (h * (outside + 1) + 2) < T
    assert 10 * (2 * (k // 2 - 4 * T) - 4 * d - 1) > 9 * k
    assert 9 * k * s > 10 * (2 * k + 1) * d
    if d:
        assert 2 * t * (d - outside) > 2 * alpha
    print(
        f"h={h}, k={k}, {s} arms, {length} exchanges, "
        f"minimum word distance {sep}, separation at least {min(p - 4, sep)}"
    )


def compare(h, paths):
    """Build the full disjointness graph on a bundle of interiors."""
    distance = sum(paths[0])
    k = distance + 2
    full = set(range(2 * k + h))
    left = frozenset(range(k))
    weights = Counter()
    side = {}
    rights = set()
    for index, path in enumerate(paths):
        assert sum(path) == distance
        axis = list(range(distance))
        offset = index % distance
        axis = axis[offset:] + axis[:offset]
        site = left
        for position, g in enumerate(path):
            group = axis[:g]
            axis = axis[g:]
            next_site = (site - set(group)) | {k + i for i in group}
            other = frozenset(full - (site | next_site))
            assert len(other) == k + h - g
            weights[other] += 1
            if position + 1 != len(path):
                weights[next_site] += 1
            site = next_site
        rights.add(site)
    assert len(rights) == 1
    right = rights.pop()
    assert left & right and len(left - right) == distance
    for row in weights:
        assert (k - 1 in row) == (k - 2 in row)
        side[row] = int(k - 1 not in row)
    for v, w in combinations(weights, 2):
        assert v & w or side[v] != side[w]

    def optimum(choices):
        if not choices:
            return 0
        first, *tail = choices
        return max(
            optimum(tail), weights[first] + optimum([v for v in tail if v & first])
        )

    values = {}
    for x, y in product((0, 1), repeat=2):
        candidates = [
            v for v in weights if (not x or v & left) and (not y or v & right)
        ]
        values[x, y] = optimum(candidates)
    # All four conditions occur among the point stars.
    for i in full:
        assert (
            sum(w for v, w in weights.items() if i in v)
            == values[i in left, i in right]
        )
    c = values[0, 0] + values[1, 1] - values[0, 1] - values[1, 0]
    assert c == len(paths)
    assert sum(len(v) * w for v, w in weights.items()) == (
        (k + h) * values[0, 0] + k * values[1, 1] - distance * c
    )
    assert (
        sum((k + h - len(v)) * w for v, w in weights.items() if side[v]) == distance * c
    )


def check_intervals():
    # The selected pairs occur consecutively in the ordinary point
    # order. Check the interval bound for a differently chosen list.
    checked = 0
    for t in range(3, 19):
        s = 2 * t + 1
        for first in range(s):
            for index in range(8):
                a, b = index * s // 8, (index + 1) * s // 8
                sequence = [(first + t - 1) % s] + [
                    (first + i) % s for i in range(t - 1)
                ]
                used = set()
                for i in sequence:
                    used.add(i)
                    starts = sum(
                        j in used and (j == a or j - 1 not in used) for j in range(a, b)
                    )
                    assert starts <= 2
                    checked += 1
    print("Block interval prefix checks:", checked)


if __name__ == "__main__":
    for t in range(2, 51):
        for even in (False, True):
            sorted_example(t, even)
    print("Sorted arms: 98 defect-one shortcuts")
    check_intervals()
    for h in (3, 4, 5, 7):
        for j in range(4):
            compare(h, [[1] * (h + j), [h] + [1] * j, [1] * j + [h]])
    print("16 conditional maxima tables with ordinary and grouped exchanges")
    for h, t in [(3, 10000), (3, 50000), (4, 20001), (7, 10001), (15, 12000)]:
        schedule(h, t)

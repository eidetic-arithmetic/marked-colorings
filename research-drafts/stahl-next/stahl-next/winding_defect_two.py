"""Check all K4 odd subdivisions at strict defect-two load on the first swap."""

import json
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from pathlib import Path

from winding_obstructions import matrices, verify_torus


def bits(mask):
    while mask:
        p = mask & -mask
        yield p
        mask ^= p


def check(record):
    a, b = record["a"], record["b"]
    k = a + b
    n = 2 * k + 2
    ground = (1 << n) - 1
    choices = matrices(a, b, record["transfer"])
    high = {}
    assert verify_torus(*next(choices), record["first"], high) == (0, 1)
    assert verify_torus(*next(choices), record["second"], high) == (1, 0)
    high = set(high.values())
    middle = {ground ^ m for m in high}
    assert high.isdisjoint(middle)
    small = {m ^ p for m in high for p in bits(m)}
    up = {s: [m for m in high if m & s == s] for s in small}

    # Full small-small edges with two exposed endpoints.
    @lru_cache(None)
    def full(x, y):
        if x > y:
            return full(y, x)
        if not x & y:
            return True
        for first, other in ((x, y), (y, x)):
            for h in up[first]:
                if (h ^ first) & other:
                    continue
                for p in bits(x & y):
                    if full(h ^ p, other):
                        return True
        return False

    assert all(not full(s, s) for s in small)
    seen = {s: set() for s in small}
    for x, y in combinations(small, 2):
        if full(x, y):
            seen[x].add(y)
            seen[y].add(x)

    # Forward shortest exchange paths that start at a small site.
    # Their high visits yield all loss-zero mixed edges.
    mixed = {m: set() for m in middle}
    adj = {s: seen[s].copy() for s in small}
    for s in small:
        reach = {s}
        queue = [s]
        for u in queue:
            for h in up[u]:
                if (h ^ u) & s:
                    continue
                mixed[ground ^ h].add(s)
                for p in bits(s & u):
                    target = h ^ p
                    if target not in reach:
                        reach.add(target)
                        queue.append(target)
        # An unexposed other endpoint cannot move. At the disjoint end
        # it must contain the entire deleted set s minus u.
        for u in reach:
            for p, q in combinations(bits(ground ^ (u | s)), 2):
                other = ground ^ u ^ p ^ q
                if other not in small:
                    adj[s].add(other)

    # A general edge with cost e. The state is low and the target is high.
    @lru_cache(None)
    def path(u, target, e):
        insert = target & ~u
        remove = u & ~target
        if not remove:
            return e == 0 and insert.bit_count() in (1, 2)
        if remove.bit_count() < 2 * e:
            return False
        for gain in (1, 2):
            if u.bit_count() + gain > k + 2:
                continue
            for incoming in combinations(bits(insert), gain):
                h = u | sum(incoming)
                if h.bit_count() == k + 1 and h not in high:
                    continue
                for loss in (1, 2):
                    if loss > e + 1 or h.bit_count() - loss < k:
                        continue
                    for outgoing in combinations(bits(remove), loss):
                        v = h ^ sum(outgoing)
                        if v.bit_count() == k + 1 and v not in middle:
                            continue
                        if path(v, target, e + 1 - loss):
                            return True
        return False

    # A middle-middle edge of loss one must consist of one run of low
    # middle exchanges, then the double deletion, then a run of high
    # middle exchanges. The two runs together use p-2 exchanges.
    def distance(x, y):
        return (x ^ y).bit_count() // 2

    reachable = {}
    for h in high:
        reach = {h}
        queue = [h]
        for v in queue:
            for w in high - reach:
                if distance(v, w) == 1 and distance(h, w) == distance(h, v) + 1:
                    reach.add(w)
                    queue.append(w)
        reachable[h] = reach

    mm = {m: set() for m in middle}
    for x, y in combinations_with_replacement(middle, 2):
        p = (x & y).bit_count()
        if any(
            distance(u, ground ^ x) + distance(v, ground ^ y) == p - 2
            and distance(ground ^ u, v) == 2
            for u in reachable[ground ^ x]
            for v in reachable[ground ^ y]
        ):
            mm[x].add(y)
            mm[y].add(x)
    assert all(x not in mm[x] for x in middle)

    print(
        "rows and pairs",
        len(small),
        len(middle),
        sum(map(len, seen.values())) // 2,
        sum(map(len, mixed.values())),
        sum(map(len, mm.values())) // 2,
        flush=True,
    )

    # A fourth small branch is sought only among full neighbors of some
    # exposed small or middle row. In particular no other unexposed set
    # is needed, even though all k-sets are eligible.
    pool = sorted(set.union(*adj.values()) | small)
    index = {s: i for i, s in enumerate(pool)}

    def bitset(values):
        work = bytearray((len(pool) + 7) // 8)
        for v in values:
            i = index[v]
            work[i // 8] |= 1 << (i % 8)
        return int.from_bytes(work, "little")

    stars = {p: bitset(v for v in pool if v & p) for p in bits(ground)}
    adjbits = {x: bitset(adj[x]) for x in small}
    mixbits = {x: bitset(mixed[x]) for x in middle}

    def fourth(x, y, z, mask, number_middle):
        if x & y & z:
            return 0
        uncovered = ground ^ (x | y | z)
        if uncovered.bit_count() > 4 - number_middle:
            return 0
        double = (x & y) | (y & z) | (x & z)
        for p in bits(uncovered):
            mask &= stars[p]
            if not mask:
                return 0
        for p in bits(double):
            mask &= ~stars[p]
            if not mask:
                return 0
        return mask

    # Three middle branches. All middle-middle edges have cost one,
    # all mixed edges cost zero. Repetitions are ruled out by mm.
    for x, y, z in combinations(middle, 3):
        if y in mm[x] and z in mm[x] & mm[y]:
            assert not fourth(x, y, z, mixbits[x] & mixbits[y] & mixbits[z], 3)
    print("three middle branches excluded", flush=True)

    # Two middles. At most one unit after the compulsory middle-middle
    # cost. Even allowing any edge at the extra unit cannot succeed.
    for x, y in combinations_with_replacement(middle, 2):
        common = mixbits[x] & mixbits[y]
        for z in mixed[x] & mixed[y]:
            if x not in mm[y]:
                possible = common & adjbits[z]
            else:
                possible = common | (adjbits[z] & (mixbits[x] | mixbits[y]))
            assert not fourth(x, y, z, possible, 2), (x, y, z)
    print("two middle branches excluded", flush=True)

    # One middle. Choose two small rows with all three edges of their
    # triangle at zero loss. Only the fourth row can incur the one loss.
    attempted = 0
    for x in middle:
        for y, z in combinations(mixed[x], 2):
            if z not in seen[y]:
                continue
            for bit in bits(fourth(x, y, z, adjbits[y] & adjbits[z], 1)):
                d = pool[bit.bit_length() - 1]
                attempted += 1
                assert not path(d, ground ^ x, 1)
            for bit in bits(fourth(x, y, z, mixbits[x] & (adjbits[y] | adjbits[z]), 1)):
                d = pool[bit.bit_length() - 1]
                attempted += 1
                if d in seen[y]:
                    assert not path(z, ground ^ d, 1)
                if d in seen[z]:
                    assert not path(y, ground ^ d, 1)
    print("one middle branch excluded", attempted, flush=True)

    # No middles. All six edges are full. At most two branches are
    # unexposed because any two unexposed endpoints must be disjoint,
    # and three disjoint k-sets do not fit. With three or more exposed
    # ones use the bitset test. With only two exposed, the other two
    # omit just two points and are disjoint.
    for x, y in combinations(small, 2):
        if y not in seen[x]:
            continue
        for z in seen[x] & seen[y]:
            if z < x and z < y:
                assert not fourth(x, y, z, adjbits[x] & adjbits[y] & adjbits[z], 0)
        both = x & y
        if both.bit_count() > 2:
            continue
        common = {v for v in (adj[x] & adj[y]) - small if not v & both}
        for u in common:
            for extra in combinations(bits((x ^ y) & ~u), 2 - both.bit_count()):
                v = ground ^ u ^ both ^ sum(extra)
                assert v not in common
    print("all-small case excluded, pool", len(pool), flush=True)


if __name__ == "__main__":
    check(
        json.loads(Path(__file__).with_name("winding_obstructions.json").read_text())[0]
    )

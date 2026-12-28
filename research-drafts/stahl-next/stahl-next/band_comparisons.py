"""Replay the signed row, split and extension identities on six points."""

from collections import Counter
from itertools import combinations, product

from exchange_payments import F, N, gate, singles

ALL = F[N]
SIX = range(1, N)


def submasks(mask):
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x - 1) & mask


def add(bit_masks):
    # Exact distribution of signed linear combinations over all names.
    result = {0: ALL}
    for factor, ones in bit_masks:
        updated = Counter()
        for v, bits in result.items():
            if part := bits & ~ones:
                updated[v] |= part
            if part := bits & ones:
                updated[v + factor] |= part
        result = updated
    return result


def check(v, w, interior, far, loss, tally):
    failed = F[v] ^ F[w] ^ (ALL if far else 0)
    j = ((v ^ w) ^ (N if far else 0)).bit_count()
    assert j > 0
    assert all(not ((loss >> p) & 1) for p in POINTS)
    for high in product((0, 1), repeat=len(interior)):
        statuses = {v: 1, w: 1}
        if any(statuses.setdefault(x, sign) != sign for x, sign in zip(interior, high)):
            continue
        if any(statuses.get(N ^ x) == sign for x, sign in statuses.items()):
            continue
        rows = [(1, N ^ v), (1, N ^ w)]
        for x, sign in zip(interior, high):
            rows.append((-2, N ^ x) if sign else (2, x))
        b = 2 + far - 2 * sum(high)
        assert sum(a for a, _ in rows) == 2 * b and j >= b
        expression = [(a, F[x]) for a, x in rows] + [(1, failed), (2, loss)]
        assert add(expression) == {b: ALL}
        tally["split" if far else "intersection", b] += 1


def point_columns():
    for i in singles(N):
        support = ALL
        for a in SIX:
            support &= F[a] if i & a else ~F[a]
        assert support.bit_count() == 1
        yield support.bit_length() - 1


POINTS = list(point_columns())


def local():
    tally = Counter()
    for v, w in combinations(SIX, 2):
        if N ^ v == w:
            continue
        overlap = v & w
        if overlap:
            check(v, w, [overlap], False, gate(v, w), tally)
        choices = []
        for p in submasks(overlap):
            a, b = v ^ p, w ^ (overlap ^ p)
            if not a or not b:
                continue
            assert not (F[a] & F[b])
            active = F[a] | F[b]
            loss = (F[v] | F[w]) & ~active
            first, second = gate(N ^ a, N ^ b), gate(N ^ v, N ^ w)
            assert not second & ~first and first ^ second == loss
            check(v, w, [a, b], True, loss, tally)
            choices.append((active, loss))
        for (s, err), (t, err2) in combinations(choices, 2):
            assert s ^ t == err ^ err2
            tally["difference", 0] += 1
    return sorted(tally.items())


def extension(k):
    # Also test the full interior of the cube to allow disjoint highs.
    band = [x for x in SIX if k <= x.bit_count() <= 6 - k]
    # Deduplicate restrictions of full increasing self-dual names.
    restrictions = {
        frozenset(x for x in band if F[x] >> j & 1) for j in range(ALL.bit_count())
    }
    # Enumerate just the assignments surviving the three two-row tests.
    # Opposite truth values are assigned together on each branch.
    low = {
        x
        for x in band
        if x.bit_count() == k or (k < x.bit_count() < 6 - k and x > N ^ x)
    }
    if k == 1:
        # Make some pairs high so the third test is nonvacuous.
        low.remove(3 | 32 | 16)
        low.add(N ^ (3 | 32 | 16))
    high = sorted(N ^ x for x in low)
    seen = Counter()
    forbidden = set()
    for v, w in combinations(high, 2):
        a, b = N ^ v, N ^ w
        if not (a & b):
            forbidden.add(frozenset((a, b)))
            seen["two lows"] += 1
        if a & b == a or a & b == b:
            forbidden.add(frozenset((a, w) if a & b == a else (v, b)))
            seen["nested"] += 1
        if not (v & w):
            forbidden.add(frozenset((v, w)))
            seen["two highs"] += 1
    assert all(len(pair) == 2 for pair in forbidden)

    def visit(i, active):
        if i == len(high):
            yield frozenset(active)
            return
        for a in [high[i], N ^ high[i]]:
            if all(frozenset((a, b)) not in forbidden for b in active):
                yield from visit(i + 1, active + [a])

    assert set(visit(0, [])) == restrictions
    return len(restrictions), dict(seen)


if __name__ == "__main__":
    print("Signed cases and differences over", ALL.bit_count(), "names", local())
    for k in [2, 1]:
        print("Complementary readings after pair tests", k, extension(k))

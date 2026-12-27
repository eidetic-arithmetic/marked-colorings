"""Local integer and truth-table checks for triangular-marks.tex."""
from itertools import product
from math import isqrt


def test_pins():
    # p = r + x. The index t of p tests falsity in sector t.
    for r, bits in product(range(3), product((0, 1), repeat=3)):
        forbidden = any((r + bit) % 3 == t for t, bit in enumerate(bits))
        if not bits[r]:
            assert forbidden
        if sum(bits) == 1:
            value = (r - bits.index(1)) % 3
            if value == 0:
                assert not forbidden
    for t in range(3):
        assert sorted((r - t) % 3 for r in range(3)) == [0, 1, 2]


def check(q):
    m = (isqrt(8 * q - 1) + 1) // 2
    assert m * (m - 1) // 2 < q <= m * (m + 1) // 2
    full = (1 << q) - 1
    prefix = [0]
    blocks = [0]
    for i in range(1, m):
        d = ((1 << i) - 1) << prefix[-1].bit_count()
        assert d & prefix[-1] == 0
        blocks.append(d)
        prefix.append(prefix[-1] | d)
    blocks.append(0)
    last = prefix[-1] | (1 << prefix[-1].bit_count())
    assert last <= full
    anchor = full | (full << q)
    endpoints = [full << (2 * q)]
    for i in range(1, m + 1):
        h = last if i == m else prefix[max(0, i - 2)]
        d = blocks[i]
        assert h & d == 0
        c = full ^ (h | d)
        event = h | (d << q) | (c << (2 * q))
        assert event.bit_count() == q
        endpoints.append(event)
    # Read from the joint events, including unused positions in the final row.
    next_value = 1
    for i, event in enumerate(endpoints):
        for j in range(i):
            assert (anchor & (event | endpoints[j])).bit_count() == next_value
            next_value += 1
    assert next_value - 1 >= q
    assert (anchor & (endpoints[0] | endpoints[0])).bit_count() == 0
    return next_value - 1


if __name__ == "__main__":
    test_pins()
    denominators = set(range(1, 1025))
    for m in (60, 100, 150):
        q = m * (m + 1) // 2
        denominators.update([q - 1, q, q + 1])
    print("sector tests passed")
    print(len(denominators), "grids,", sum(map(check, sorted(denominators))),
          "positive positions")

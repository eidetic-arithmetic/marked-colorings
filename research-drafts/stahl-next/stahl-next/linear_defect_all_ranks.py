#!/usr/bin/env python3
"""Check the nondivisible-rank block adjustments."""

from itertools import product


def increments(mass, size):
    return [(j + 1) * mass // size - j * mass // size for j in range(size)]


def prefixes(items):
    result = [0]
    for value in items * 2:
        result.append(result[-1] + value)
    return result


def check(h, l, r):
    s, k = 2 * l + 1, h * l - r
    shortened = increments(2 * r, s)
    roots = increments(k, s)
    sizes = [h - d for d in shortened]
    if h == 3:
        donors = [j for j in range(s) if shortened[j] and roots[j] == 2]
        receivers = [j for j in range(s) if not shortened[j] and roots[j] == 1]
        assert len(receivers) >= len(donors)
        for a, b in zip(donors, receivers):
            roots[a] -= 1
            roots[b] += 1
    assert sum(roots) == k and sum(sizes) == 2 * k + h
    assert all(1 <= root < size for root, size in zip(roots, sizes))
    root_prefix = prefixes(roots)
    short_prefix = prefixes(shortened)
    exterior_extra_prefix = prefixes([b - a - 1 for a, b in zip(roots, sizes)])

    def count(prefix, start, size):
        start %= s
        return prefix[start + size] - prefix[start]

    intervals = [(j * s // 8, (j + 1) * s // 8) for j in range(8)]
    for i in range(s):
        delta = count(short_prefix, i, l)
        excess = r - delta
        assert excess in (r // s, (r + s - 1) // s)
        assert abs(s * count(root_prefix, i, l) - k * l) <= 5 * s
        R = k - count(root_prefix, i, l)
        assert 2 * R >= k - 10 and 2 * R <= k + 2 * h + 10
        # All boundary sectors and the marker interval may be left intact.
        a, b = next(
            (a, b) for a, b in intervals if 0 < (a - i) % s and (a - i) % s + b - a < l
        )
        assert (
            count(exterior_extra_prefix, i + 1, l - 2)
            - count(exterior_extra_prefix, a, b - a)
            > excess
        )
        start = i + l + 2
        length = l - 2
        for boundary in (i + l, i + l + 1, i - l + 1):
            assert (start - boundary) % s + length <= l
        if l >= 10001:
            T = k // 100
            assert count(exterior_extra_prefix, a, b - a) > 2 * (T // 2)
            assert 20 * (T // 2 - 4 - excess) > T
            assert R - l - 1 > 6 * T + 2 * h
            assert T / 2 < R - (k // 2 - T) <= R - (k // 2 - 2 * T) < 3 * T
        assert count(root_prefix, start, length) > length


def main():
    widths = (3, 4, 5, 6, 7, 8, 15)
    scales = (400, 10000, 10001)
    tested = 0
    for h, l in product(widths, scales):
        for r in range(h):
            check(h, l, r)
            tested += 1
    for h in (20005, 68000, 1000003):
        for r in (h // 3, h // 2, h - 1):
            check(h, 10001, r)
            tested += 1
    print(f"Checked nondivisible-rank adjustments in {tested} cases.")


if __name__ == "__main__":
    main()

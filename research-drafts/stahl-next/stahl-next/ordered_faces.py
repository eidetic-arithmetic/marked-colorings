"""Check the excess formula and first distance for code-indexed cube maps."""

from itertools import combinations, product
from random import Random


def ball(bits, radius):
    return [
        z for z in range(1 << bits)
        if z.bit_count() <= radius
    ]


def check(n, s, delta, words):
    # Input signs are encoded by bits. The first coordinate has index 0.
    m = n - 1
    mask = (1 << m) - 1
    assert len(words) == 1 << m
    assert all(0 <= a < 1 << (2 * s) for a in words)
    D = max((i ^ j).bit_count() for i in range(1 << m)
            for j in range(1 << m) if words[i] == words[j])
    code = set(words)
    assert all((a ^ b).bit_count() < delta for a, b in combinations(code, 2))

    def key(x):
        return (x >> 1) ^ (mask if x & 1 else 0)

    def labels(x):
        f = sum((x >> i & 1) * ((1 << (2 * s)) - 1) << (2 * s * i)
                for i in range(n))
        f += (x & 1) * ((1 << delta) - 1) << (2 * s * n)
        return f ^ words[key(x)]

    image = [labels(x) for x in range(1 << n)]
    ones = (1 << (2 * s * n + delta)) - 1
    assert all(image[x] ^ image[~x] == ones for x in range(1 << n))
    r, pairs = n + 1, 0
    for x, y in combinations(range(1 << n), 2):
        distance = (x ^ y).bit_count()
        excess = (image[x] ^ image[y]).bit_count() - 2 * s * distance
        diff = (words[key(x)] ^ words[key(y)]).bit_count()
        assert excess == (delta - diff if (x ^ y) & 1 else diff)
        if excess >= delta:
            r = min(r, distance)
        pairs += 1
    assert r == n - D
    return pairs


def main():
    rng = Random(291)
    cases, total = 0, 0
    for n in range(2, 9):
        for s, delta in product((1, 2, 4), (3, 4, 5, 6)):
            code = ball(2 * s, (delta - 1) // 2)
            for _ in range(3):
                words = rng.choices(code, k=1 << (n - 1))
                total += check(n, s, delta, words)
                cases += 1
        s = 1 << (n - 2)
        total += check(n, s, 3, [1 << i for i in range(2 * s)])
        cases += 1
    print(cases, 'maps,', total, 'pairs')


if __name__ == '__main__':
    main()

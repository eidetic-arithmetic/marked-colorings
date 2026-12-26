"""Integer core-profile checks for Six-Three-Weights.md."""

from math import comb


def choose(n, k):
    return comb(n, k) if n >= k else 0


def suppress(sizes, needed):
    """Can the general cycle lemma handle this many largest cores?"""
    if len(sizes) < needed:
        return False
    donors = 0
    for step, size in enumerate(sizes[-needed:]):
        if size < 2:
            return False
        donors -= max(0, step - 2 * size + 3)
        if donors < 0:
            return False
        donors += int(step < 2 * size - 4)
    return True


def profiles(names, budget, deficit=6):
    """Counts indexed by core size 0 through 6, spending at most budget."""
    if not deficit:
        yield (names,)
        return
    for count in range(min(names, budget // deficit) + 1):
        for rest in profiles(names - count, budget - count * deficit, deficit - 1):
            yield (count,) + rest


def capacity(c, n):
    for deleted in (0, c[1]):
        v = n - deleted
        empty = choose(v - 1, 5) if v >= 12 else choose(v, 6)
        room = c[0] * empty + (c[1] - deleted) * choose(v - 1, 5)
        room += sum(c[i] * choose(v - i, 6 - i) for i in range(2, 7))
        if room < choose(v, 6):
            return False
    return True


def survivors(n, b, start):
    for t in range(start, 6 * (n - b) // (n - 6) + 1):
        r = n - b + t
        for c in profiles(r, 6 * r - t * n):
            if not capacity(c, n):
                continue
            sizes = [i for i, count in enumerate(c) for _ in range(count)]
            if suppress(sizes, t + 11 - b):
                continue
            if n >= 13 and suppress(sizes[:-t], 12 - b):
                continue
            yield t, c


def main():
    rows = [(7, 3, 12, 23), (6, 4, 14, 17), (5, 4, 13, 13), (4, 5, 14, 17)]
    for b, start, lo, hi in rows:
        counts = []
        for n in range(lo, hi + 1):
            kept = list(survivors(n, b, start))
            if (b, n) == (7, 12):
                assert len(kept) == 3
                for t, c in kept:
                    assert t == 3 and c[0] + c[1] == 2
                    assert sum(c[i] * choose(12 - i, 6 - i) for i in range(2, 7)) <= 12
            elif (b, n) == (5, 13):
                assert len(kept) == 23
                for t, c in kept:
                    assert t == 4 and sum(i * v for i, v in enumerate(c)) <= 56
            else:
                assert not kept
            counts.append(len(kept))
        print("b =", b, "orders", lo, "through", hi, "survivors", counts)
    small = [c for t, c in survivors(13, 5, 3) if t == 3]
    assert len(small) == 422
    final = [c for c in small if sum(i * v for i, v in enumerate(c)) >= 50]
    assert final == [(1, 2, 0, 0, 0, 0, 8)]
    print("Thirteen points, eleven names, before and after the overlap test:", len(small), final)


if __name__ == "__main__":
    main()

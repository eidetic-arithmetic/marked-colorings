"""Verify the local identity and the signed two-tier extensions."""


def event(w):
    pivot = sorted(w)[len(w) // 2]
    if abs(pivot) > 1:
        return 0  # The swap is immaterial, and we only count differences.
    j = w.index(pivot)
    return int(all((w[(i + j) % len(w)] < pivot) == (i % 2)
                   for i in range(1, len(w))))


def shortened(v):
    j = v.index(1)
    return j % 2 and v[1:j] == [-2, 2] * (j // 2) and (
        v[j + 1:] == [-2, 2] * ((len(v) - 1 - j) // 2))


def local(l):
    for j in range(1, l):
        for mask in range(1 << (l - 2)):
            b = [2 if mask >> i & 1 else -2 for i in range(l - 2)]
            old = [-1] + b[:j-1] + [1] + b[j-1:]
            new = [1] + b[:j-1] + [-1] + b[j-1:]
            expected = sum((-1)**(i-1) * shortened(old[:i] + old[i+1:])
                           for i in range(1, l) if i != j)
            assert event(old) - event(new) == expected


def insert(mask, i, bit):
    return (mask & ((1 << i) - 1)) | (((mask >> i) * 2 + bit) << i)


def ordinary(m, x):
    l = 2 * m - 1
    mask = (1 << m) - 1
    small = mask >> 1
    p = [0] * (mask + 1)
    for i in range(m):
        p[((x | x << m) >> i) & mask] += 1
    correction = [(p[i] << m) - ((p[i & small] + p[(i & small) + small + 1]) << (m - 1))
                  for i in range(mask + 1)]
    weights = [0] * (1 << l)
    projected = [0] * (mask + 1)
    for s in range(1 << l):
        w = s | (s << l)
        h = sum(((s >> j) & 1) << (2 * j % l) for j in range(l))
        weights[h] = m + sum(correction[(w >> j) & mask] for j in range(l))
        projected[s & mask] += weights[h]
    assert projected == [v << l for v in p]
    for y in range(1 << (l - 1)):
        assert not sum((-1)**(i-1) * weights[insert(y, i, z)]
                       for i in range(1, l) for z in range(2))


if __name__ == "__main__":
    for m in range(2, 8):
        l = 2 * m - 1
        local(l)
        orbits = {min(((x | x << m) >> i) & ((1 << m) - 1) for i in range(m))
                  for x in range(1 << m)}
        for x in sorted(orbits):
            ordinary(m, x)
        print(m, (l - 1) << (l - 2), len(orbits), len(orbits) << (l - 1))

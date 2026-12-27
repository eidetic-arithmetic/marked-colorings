"""Small independent checks of the Boolean-face map in Rare-Name-Grid.md."""

from itertools import product


def boundary(face):
    base, axes = face
    return frozenset(
        (base | value, axes ^ bit)
        for bit in bits(axes)
        for value in (0, bit)
    )


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


def check(n, k):
    """Check every graph map fixing zero from the k-cube to the n-cube."""
    adjacent = [{v} | {v ^ (1 << i) for i in range(n)} for v in range(1 << n)]
    faces = [(v, a) for v, a in product(range(1 << n), repeat=2) if not v & a]
    by_boundary = {boundary(f): f for f in faces if f[1]}
    assert len(by_boundary) == len(faces) - (1 << n)
    inputs = sorted(
        [(v, a) for v, a in product(range(1 << k), repeat=2) if a and not v & a],
        key=lambda x: x[1].bit_count(),
    )
    sides = {f: boundary(f) for f in inputs}
    vertices = [0]
    total = full = 0

    def extend():
        nonlocal total, full
        i = len(vertices)
        if i < 1 << k:
            for w in set.intersection(*(adjacent[vertices[i ^ a]] for a in bits(i))):
                vertices.append(w)
                extend()
                vertices.pop()
            return
        total += 1
        images = {(i, 0): (v, 0) for i, v in enumerate(vertices)}
        for face in inputs:
            cycle = set()
            for side in sides[face]:
                if images[side] is not None:
                    cycle ^= {images[side]}
            images[face] = by_boundary[frozenset(cycle)] if cycle else None
            if cycle:
                v, a = face
                actual = {vertices[v | j] for j in range(1 << k) if not j & ~a}
                u, b = images[face]
                assert {u | j for j in range(1 << n) if not j & ~b} <= actual
                assert len(cycle) == 2 * a.bit_count()
        full += images[inputs[-1]] is not None

    extend()
    # Once zero is fixed, the full cubes are the ordered coordinate injections.
    expected = 1
    for j in range(k):
        expected *= n - j
    assert full == expected
    print(f"{k} into {n} bits, {total} maps, {full} nonzero top faces")


if __name__ == "__main__":
    for dimension in range(1, 4):
        check(4, dimension)

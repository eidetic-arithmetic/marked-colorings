"""Small configurations for the preferences on ordinary pairs.

A pair or triple is the bitmask of its points. A center is one bit.
The path vertices are distinct pairs and each consecutive two are
disjoint. The two triples on a step have the center in common.
"""

from functools import lru_cache
from itertools import combinations


@lru_cache(None)
def bits(mask):
    return tuple(1 << i for i in range(mask.bit_length()) if mask >> i & 1)


@lru_cache(None)
def pairs(mask):
    return tuple(a | b for a, b in combinations(bits(mask), 2))


def equalities(vertices, centers):
    """Return forced equalities between tuple indices, or reject the path."""
    triples = []
    for j, x in enumerate(centers):
        triples.append((vertices[j] | x, j + 1))
        triples.append((vertices[j + 1] | x, j))
    for (d, i), (e, j) in combinations(triples, 2):
        if not d & e:
            return None
    sites = {d for d, i in triples}
    # All triples avoiding the same pair have the same tuple.
    classes = list(range(len(vertices)))
    for f in sorted({f for d in sites for f in pairs(d)}):
        ids = {classes[i] for d, i in triples if not d & f}
        if len({i % 2 for i in ids}) > 1:
            return None
        if len(ids) > 1:
            common = min(ids)
            classes = [common if i in ids else i for i in classes]
    # A vertex disjoint from another in its own part must meet
    # both the deficient and the full lift at every incident step.
    for i, f in enumerate(vertices):
        if sum(not g & f for g in vertices[i % 2::2]) > 1:
            return None
        for g in vertices[i % 2::2]:
            if g & f:
                continue
            for j in (i - 1, i + 1):
                if not 0 <= j < len(vertices):
                    continue
                x = centers[min(i, j)]
                u = g ^ x
                if not g & x or u & vertices[j] or (f | u) in sites:
                    return None
    return classes


def extend(vertices, centers):
    """Introduce new points in order of first appearance."""
    n = max(vertices + centers).bit_length()
    last = vertices[-1]
    for f in pairs((1 << (n + 2)) - 1):
        if f & last or f in vertices:
            continue
        # Either one new point n or two new points n,n+1.
        if f >> n == 2:
            continue
        end = vertices + (f,)
        m = max(n, f.bit_length())
        for x in bits(((1 << (m + 1)) - 1) ^ (last | f)):
            new = centers + (x,)
            classes = equalities(end, new)
            if classes is not None:
                yield end, new, classes


def check():
    layer = [((3, 12), (16,), [0, 1])]
    for length in range(2, 10):
        layer = [new for p, x, _ in layer for new in extend(p, x)]
        if length not in (5, 7, 9):
            continue
        count = 0
        for p, x, labels in layer:
            if length == 9:
                # The class label is the least index in its class.
                # Count any path with more than one class on either side.
                count += labels != [0, 1] * 5
                continue
            negative = {labels[0], labels[2], labels[-3], labels[-1]}
            positive = {labels[1], labels[-2]}
            if negative & positive:
                continue
            count += 1
            assert length == 5
            # An empty pair disjoint from p[0] must join p[2] to p[3].
            for a in bits(p[2]):
                for b in bits(p[3]):
                    assert (a | b) & p[0] or (a | b) in p
        assert count == (4 if length == 5 else 0)
        print(length, len(layer), count)


if __name__ == "__main__":
    check()

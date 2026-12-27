"""Count the actual cyclic cells of Tree-Polygon-Space.md.

Nick Etz and Jason Gray, with OpenAI assistance.
"""

from itertools import combinations
from math import factorial


def histories(b, r):
    n = b*r + 2
    ground = set(range(n))
    full = (1 << n) - 1
    d = (n-r)//2

    def partitions(points, groups):
        sizes = r if groups else r-1
        if len(groups) == b:
            x, z = sorted(points)
            for x, z in ((x, z), (z, x)):
                yield groups, x, z
            return
        for group in combinations(sorted(points), sizes):
            mask = sum(1 << y for y in group)
            yield from partitions(points.difference(group), groups + (mask,))

    for q in ground:
        for groups, x, z in partitions(ground - {q}, ()):
            cuts = (groups[0] | (1 << q),) + groups[1:]
            first = (1 << x) | sum(cuts[2::2])
            for i in range(b):
                for j in range(i, b):
                    current = first
                    word = []
                    for t in range(b):
                        slot = [current]
                        if i == t:
                            current ^= (1 << q) | (1 << x)
                            slot.append(current)
                        if j == t:
                            current ^= (1 << q) | (1 << z)
                            slot.append(current)
                        assert all(value.bit_count() == d for value in slot)
                        omitted = cuts[(t+1) % b]
                        assert not current & omitted
                        word.append(tuple(slot))
                        current ^= full ^ omitted
                    assert current == first
                    yield tuple(word)


def boundary(word):
    for j, slot in enumerate(word):
        if len(slot) > 1:
            for t in range(len(slot)):
                yield word[:j] + (slot[:t] + slot[t+1:],) + word[j+1:]


def canonical(word):
    return min(word[i:] + word[:i] for i in range(len(word)))


def check(b, r):
    faces = {canonical(word) for word in histories(b, r)}
    edges = {canonical(edge) for word in faces for edge in boundary(word)}
    vertices = {canonical(word) for edge in edges for word in boundary(edge)}
    n, t, s = b*r+2, (b-1)//2, r+1
    triangles = r * factorial(n) // (factorial(r)**b)
    assert len(faces) == triangles * b*(b+1)//2
    assert len(edges)*r*s == triangles*(s + 2*r*(t*(t+1)*s + t*t))
    assert len(vertices)*2*r*s*s == triangles*(
        2*s + r*(t*(t+1)*s*s + 2*t*(t-1)*s + t*(t-1)))
    print(b, r, len(vertices), len(edges), len(faces),
          len(faces) - len(edges) + len(vertices))


if __name__ == "__main__":
    check(3, 1)
    check(3, 2)
    check(5, 1)

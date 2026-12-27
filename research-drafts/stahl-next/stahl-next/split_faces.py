"""The ten vertices of a four-face in Two-Unit-Deficit.md. Python 3.10+, no imports beyond stdlib."""

from collections import Counter
from itertools import combinations, permutations, product


points = frozenset(range(5))
vertices = tuple(map(frozenset, combinations(sorted(points), 2)))
pairs = tuple(combinations(vertices, 2))
stars = [tuple(x for x in vertices if i in x) for i in sorted(points)]
triangles = [tuple(x for x in vertices if x <= set(t))
             for t in combinations(sorted(points), 3)]
cliques = stars + triangles
neighbors = {x: {y for y in vertices if y != x and y & x} for x in vertices}
perms = [[vertices.index(frozenset(p[t] for t in x)) for x in vertices]
         for p in permutations(sorted(points))]


def partitions(group, sign, used=0):
    """Restricted growth strings, with the two signs named separately."""
    if not group:
        if used >= 3:
            yield {}
        return
    for j in range(1, used + 2):
        for rest in partitions(group[1:], sign, max(j, used)):
            yield {group[0]: sign * j, **rest}


def labels(group, sign):
    for assignment in partitions(group, sign):
        if all(len({assignment[x] for x in clique if x in assignment}) <= 2
               for clique in cliques):
            yield assignment


def facets(high):
    yield from stars
    for star in stars:
        octa = [x for x in vertices if x not in star]
        diagonals = [(x, y) for x, y in combinations(octa, 2) if not x & y]
        red = sum(x in high for x in octa)
        if red in (0, 6):
            continue
        mixed = [d for d in diagonals if (d[0] in high) != (d[1] in high)]
        if mixed:
            axis = mixed[0]
        else:
            axis, = (d for d in diagonals if (d[0] in high) == (red == 2))
        for edge in product(*(d for d in diagonals if d != axis)):
            yield axis + edge


def boundary_nonzero(faces, label):
    counts = Counter(tuple(sorted(label[x] for x in f)) for f in faces)
    return any(n % 2 and len(set(key)) == 4 for key, n in counts.items())


def defect_check(label):
    """Enumerate defects. Every test is a necessary condition on the full graph."""
    cross = [(x, y) for x, y in pairs if label[x] * label[y] < 0]
    incident = {x: set() for x in vertices}

    def orient(x, t):
        return t if label[x] > 0 else points - t

    def column(x, t):
        return orient(x, t) - orient(x, x)

    def same(x, y):
        return label[x] * label[y] > 0

    cross = [(x, y) for x, y in cross if y in neighbors[x]]
    # source[x,y] must all be defects at x if the column toward y is a source.
    source = {(x, y): {z for z in neighbors[x] if not same(x, z)
                       and column(x, z) == column(x, y)}
              for x in vertices for y in neighbors[x] if same(x, y)}

    def possible(x, y):
        return source[x, y] <= incident[x]

    wedges = [(x, y, z) for x in vertices
              for y, z in combinations(neighbors[x], 2)
              if same(x, y) and same(x, z) and len({label[x], label[y], label[z]}) == 3]

    def passes():
        for x, y, z in wedges:
            if not (possible(x, y) or possible(x, z)):
                return False
        for x, y in source:
            X, Y = orient(x, x), orient(x, y)
            A = X & Y
            dx, dy = incident[x], incident[y]
            for t in dx - dy:
                if not A <= orient(x, t):
                    continue
                # Private at x. The column toward x is a source at y.
                k = column(x, t)
                if not possible(y, x) or any(same(y, z) and column(y, z) == k
                                             for z in neighbors[y]):
                    return False
            if label[x] == label[y] or possible(x, y):
                continue
            for z in dx:
                k = column(x, z)
                if A <= orient(x, z):
                    if z not in dy or possible(y, x):
                        continue
                    # Shared low in this row, neither direction can be private.
                    if any(column(x, a) != k for a in dx):
                        return False
                # Otherwise a second irregular row at x forces this column.
                if k <= Y:
                    return False
                t = orient(x, A | k)
                if t not in dx:
                    return False
                if t in dy and any(column(y, a) != k for a in dy):
                    return False
                for b in A:
                    if (same(x, orient(x, (X - {b}) | k)) and
                            same(y, orient(y, (Y - {b}) | k))):
                        return False
        return True

    def search(i):
        if i == len(cross):
            if passes():
                raise AssertionError((label, incident))
            return 1
        x, y = cross[i]
        count = search(i + 1)
        if incident[x] <= neighbors[y] and incident[y] <= neighbors[x]:
            incident[x].add(y)
            incident[y].add(x)
            count += search(i + 1)
            incident[x].remove(y)
            incident[y].remove(x)
        return count

    return search(0)


def run():
    shapes = assignments = nonzero = tested = 0
    for signs in product((0, 1), repeat=10):
        if not 3 <= sum(signs) <= 7:
            continue
        if any(tuple(signs[i] for i in p) < signs for p in perms):
            continue
        shapes += 1
        high = [x for x, sign in zip(vertices, signs) if sign]
        low = [x for x in vertices if x not in high]
        faces = list(facets(high))
        for r, b in product(labels(high, 1), labels(low, -1)):
            label = r | b
            if any(len({label[x] for x in cl}) > 3 for cl in cliques):
                continue
            assignments += 1
            if boundary_nonzero(faces, label):
                nonzero += 1
                count = defect_check(label)
                print(tuple(label[x] for x in vertices), count)
                tested += count
    print("signs, partitions, nonzero, defect sets", shapes, assignments, nonzero, tested)
    assert (shapes, assignments, nonzero, tested) == (26, 53, 12, 40300)


if __name__ == "__main__":
    run()

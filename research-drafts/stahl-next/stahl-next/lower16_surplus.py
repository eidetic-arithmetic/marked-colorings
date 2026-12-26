"""Finite four-cube alternatives in Lower-Surplus.md."""

from collections import Counter

VERTICES = set(range(16))
NEIGHBORS = {p: {p ^ (1 << i) for i in range(4)} for p in VERTICES}


def opposite(vertices):
    return {15 - p for p in vertices}


def components(vertices, edges):
    """Name each component by its first vertex, using only induced edges."""
    name = {}
    for root in vertices:
        if root in name:
            continue
        name[root] = root
        queue = [root]
        for p in queue:
            for q in edges[p] & vertices:
                if q not in name:
                    name[q] = root
                    queue.append(q)
    return name


def classify(free):
    occupied = VERTICES - free
    names = components(occupied, NEIGHBORS)
    if all(names[p] == names[15 - p] for p in occupied & opposite(occupied)):
        return "same component"

    boundary = free | set().union(*(NEIGHBORS[p] for p in free))
    good = boundary & opposite(boundary)
    ends = free | opposite(free)
    edges = {
        p: NEIGHBORS[p] if p in ends else NEIGHBORS[p] & ends for p in good
    }
    cert = components(good, edges)
    if any(cert[p] == cert[15 - p] for p in good):
        return "antipodal path"

    sizes = sorted(Counter(names.values()).values())
    if sizes not in ([1, 11], [1, 10]):
        raise ValueError((free, sizes))
    return tuple(sizes)


def main():
    totals = Counter()
    for mask in range(1 << 16):
        free = {p for p in VERTICES if mask & (1 << p)}
        totals[classify(free)] += 1
    print(totals)


if __name__ == "__main__":
    main()

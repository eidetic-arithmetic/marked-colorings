"""Check the linear forest for six marked triples in eight-traces.md."""
from itertools import combinations


def pairs(fresh):
    # Point 0 is fixed. First appearances among 1,...,7 are consecutive.
    for x in range(min(fresh + 1, 8)):
        for y in range(x+1, min(max(fresh, x+1) + 1, 8)):
            yield (x, y), max(fresh, y+1)


def rows(prefix=(), fresh=1):
    if len(prefix) == 3:
        yield prefix
        return
    for a, j in pairs(fresh):
        for b, k in pairs(j):
            if not prefix or prefix[-1] <= (a, b):
                yield from rows(prefix + ((a, b),), k)


def possible(row):
    # 11 represents the prescribed path starting at 0. It is never a
    # candidate endpoint. In each row the first pair competes with 0
    # for the same end of the path, so including 0 already kills it.
    triples = [pair + (8+i,) for i, entry in enumerate(row)
               for j, pair in enumerate(entry) if j or 0 not in pair]
    graph = [set() for i in range(12)]
    graph[0].add(11)
    graph[11].add(0)

    def linked(x, y):
        # Called at an endpoint of a path, possibly isolated.
        prev = None
        while x != y:
            rest = graph[x] - {prev}
            if not rest:
                return False
            prev, x = x, rest.pop()
        return True

    def hit(j):
        if j == len(triples):
            return True
        edges = list(combinations(triples[j], 2))
        if any(x in graph[y] for x, y in edges):
            return hit(j+1)
        for x, y in edges:
            if len(graph[x]) == 2 or len(graph[y]) == 2 or linked(x, y):
                continue
            graph[x].add(y)
            graph[y].add(x)
            if hit(j+1):
                return True
            graph[x].remove(y)
            graph[y].remove(x)
        return False

    return hit(0)


if __name__ == '__main__':
    count = 0
    for row in rows():
        if not possible(row):
            raise ValueError(row)
        count += 1
    print(count, 'rows, all hit by paths')

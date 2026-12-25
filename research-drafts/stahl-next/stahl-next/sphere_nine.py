"""Two mixed traces of different indexed names. See sphere-nine.md."""
from itertools import combinations, combinations_with_replacement


def subsets(r):
    return [sum(1 << x for x in t) for t in combinations(range(9), r)]


def bipartite(edges):
    adj = [[] for _ in range(512)]
    for x, y in edges:
        adj[x].append(y)
        adj[y].append(x)
    color = {}
    for start in subsets(4):
        if start in color:
            continue
        color[start] = 0
        queue = [start]
        for x in queue:
            for y in adj[x]:
                if y not in color:
                    color[y] = 1-color[x]
                    queue.append(y)
                elif color[x] == color[y]:
                    return False
    return True


def forbidden(x, y, d, e):
    def contained(t):
        return t & x == t or t & y == t

    def unsplit(t):
        return not (t & x and t & y)

    return contained(d) or contained(e) or (unsplit(d) and unsplit(e))


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    edges = [(x, y) for x, y in combinations(subsets(4), 2) if not x & y]
    assert len(edges) == 315
    excluded = []
    for a, b in combinations_with_replacement(range(1, 5), 2):
        for i in range(a+1):
            d = (1 << a)-1
            e = ((1 << b)-1) << (a-i)
            if not bipartite((x, y) for x, y in edges if forbidden(x, y, d, e)):
                excluded.append((a, b, i))
    assert excluded == [(1, b, i) for b in range(1, 5) for i in range(2)] + [
        (2, 2, 0), (2, 2, 1), (2, 3, 0), (2, 3, 1), (2, 4, 1), (3, 3, 1)]
    print('nonbipartite forbidden graphs', excluded)


if __name__ == '__main__':
    verify()

"""Arithmetic and small triple-family check for Grid-Neighborhoods.md."""

from itertools import combinations, permutations, product


def check_cuts():
    types = [(g, r, b) for g, r, b in product(range(3), range(3), range(5))
             if g+r+b <= 4]
    for x, y in product(types, repeat=2):
        g, r, b = x
        h, s, c = y
        if g+h > 2 or r+s > 2 or (b*c and b+c > 2):
            continue
        if b*c and max(g,h) == 2 and max(r,s) == 2:
            continue

        def score(i, j, u, v):
            return 2 if (i and v) or (j and u) else int(any((i, j, u, v)))

        first = score(g*r, h*s, b >= 2, c >= 2)
        second = score(g*r == 4, h*s == 4, b, c)
        loss = 8-sum(x+y)
        top = max(g+r,h+s)
        assert loss+second >= 3-int(top >= 3)+int(top <= 1)
        cost = loss+first+second
        assert cost >= 4
        if cost == 4:
            if not b:
                assert max(g,r) == 2
            if g*r == 4:
                assert c == 4
            if max(g,h,r,s) < 2:
                assert x == y == (1,1,1)


points = range(8)
triples = list(map(frozenset, combinations(points,3)))
neighbors = {t: {u for u in triples if not t & u} for t in triples}


def canonical(family):
    degree = [sum(i in t for t in family) for i in points]
    groups = [[i for i in points if degree[i] == d]
              for d in sorted(set(degree), reverse=True)]

    def image(order):
        return tuple(sorted(tuple(sorted(order.index(i) for i in t))
                            for t in family))
    return min(image(sum(p,())) for p in product(*map(permutations,groups)))


def check_families():
    rows = {((0,1,2),)}
    for size in range(2,8):
        next_rows = set()
        for row in rows:
            f = list(map(frozenset,row))
            seen = set.union(*(neighbors[t] for t in f))
            for t in triples:
                if t not in f and t not in seen and len(seen | neighbors[t]) <= 28:
                    next_rows.add(canonical(f+[t]))
        rows = next_rows
        print(size, len(rows))
        if size >= 6:
            for f in rows:
                assert max(sum(i in t and j in t for t in f)
                           for i,j in combinations(points,2)) >= size-1


if __name__ == '__main__':
    check_cuts()
    check_families()

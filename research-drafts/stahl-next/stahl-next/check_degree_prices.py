"""Independent placement and rebate checks for thirtysix.py."""
from itertools import combinations, product
from pathlib import Path

import thirtysix as prices
from five import caps
from thirtyfive import aligned
from laminar import choose, dot, saturated, unit_profiles


def placements(n, z, case):
    T = caps(n)
    seen = set()
    for t in range(7):
        triangle = t == 6
        vertices = 3 if triangle else t+1
        edges = (list(combinations(range(3), 2)) if triangle else
                 [(0, i) for i in range(1, t+1)])
        for labels in product((0, 1), repeat=vertices):
            marks = {i for i, x in enumerate(labels) if x}
            if len(marks) > z:
                continue
            if not triangle and 0 in marks and t >= 4:
                if z == 5 or (t == 5 and (case == 1 or len(marks) < 6)):
                    continue
            pure = t == 5 and 0 not in marks and len(marks) == 5
            if case == 2 and pure:
                continue
            e = sum(i not in marks and j not in marks for i, j in edges)
            marked = not triangle and any(i in marks and j in marks for i, j in edges)
            groups = [sum((i == a and j not in marks) or (j == a and i not in marks)
                          for i, j in edges) for a in marks]
            g = sum(x > 0 for x in groups)
            size = max(groups, default=0)
            # Count the union of edge extensions by inclusion-exclusion.
            f = [0]*6
            for h in range(1, len(edges)+1):
                for subset in combinations(edges, h):
                    support = set().union(*subset)
                    a, b = len(support & marks), len(support - marks)
                    for i in range(6):
                        f[i] += (-1)**(h+1)*choose(z-a, i-a)*choose(n-z-b, 5-i-b)
            rest = 0 if triangle else T[t]-sum(f)
            seen.add((tuple(f), rest, marked, t == 5, pure, e, g, size))
    got = {(*row, size if row[-1] else 0)
           for *row, size in prices.patterns(n, z, case, T)}
    assert seen == got, (z, case, seen-got, got-seen)
    return len(seen)


def scan(m, p, y, lo, levy, price):
    """Compare every integer s with the two-breakpoint calculation."""
    best = 0
    for c, v in unit_profiles(m):
        r = sum(i*a for i, a in enumerate(c, 1))
        w = saturated(m, c)
        a, j = prices.incident(m, c)
        t = dot(p, c)
        for s in range(4*c[0]+c[1]+1):
            x = max(0, 4*r-2*s)
            best = max(best, t-levy*s-y*(v+w*max(lo-s, 0))-min(y*j, y*a*x, price*x))
    assert best == prices.rebate(m, p, y, lo, levy, price)


def aligned_groups(m):
    """Keep h doubled singletons fixed and enumerate the remaining multisets."""
    points = range(m)
    sites = [set(s) for s in combinations(points, 4)]
    groups = [(i, tuple(not s.isdisjoint(g) for s in sites))
              for i in range(1, 6) for g in combinations(points, i)]

    def visit(start, left, profile, counts):
        loss = sum(max(0, x-2) for x in counts)
        least[profile] = min(loss, least.get(profile, loss))
        size = 1
        for j in range(start, len(groups)):
            length, increments = groups[j]
            if length > left:
                break
            nxt = list(profile)
            nxt[length-1] += 1
            size += visit(j, left-length, tuple(nxt),
                          tuple(a+b for a, b in zip(counts, increments)))
        return size

    size = 0
    for h in range(1, m//2+1):
        least = {}
        initial = tuple(2*len(s.intersection(range(h))) for s in sites)
        size += visit(0, m-2*h, (2*h, 0, 0, 0, 0), initial)
        assert all(aligned(m, c, h) == v for c, v in least.items())
    return size


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    print('Placements', [(z, k, placements(36, z, k)) for z in range(5, 10)
                         for k in ((0, 1, 2) if z == 6 else (0,))])
    lines = Path(prices.__file__).with_suffix('.txt').read_text().splitlines()
    for line in lines:
        z, d, case, lo, hi, *row = map(int, line.split())
        scan(36-z, row[-5:], row[1], lo, row[8], row[7])
    print('Rebates', len(lines))
    print('Aligned configurations', sum(aligned_groups(m) for m in range(4, 9)))

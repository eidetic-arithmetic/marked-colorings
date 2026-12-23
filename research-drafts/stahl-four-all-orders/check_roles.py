"""Check the compression in verify_core against literal small graphs."""
from itertools import permutations, combinations
from verify_core import options, refine, forced, capacity, costs


def graphs(t):
    if t == 5:
        return [((0,1),(0,2),(1,2))]
    return [tuple((0,i) for i in range(1,t+1))]


def pairs_inside(edges, marks):
    return sum(not marks.intersection(pair) for pair in edges)


def crossing(edges, marks, x):
    return int(any(x in pair and not marks.issuperset(pair) for pair in edges))


def degree(edges, x):
    return sum(x in pair for pair in edges)


def check():
    # At most five active vertices. Three more represent marks off the graph.
    for t in range(6):
        for edges in graphs(t):
            for E in range(1,4):
                for z in range(1,E+1):
                    if (E,z) == (3,1):
                        continue
                    for marked in combinations(range(8),z):
                        M = set(marked)
                        deg = max(degree(edges,x) for x in M)
                        if E == 1 and deg > 1:
                            continue
                        if (E,z) != (2,1) and deg >= 3:
                            continue
                        a = pairs_inside(edges, M)
                        d = dict(options(t,E,z))[a]
                        assert d <= sum(crossing(edges,M,x) for x in M)
                        if (E,z) == (2,1):
                            assert (deg >= 2) == ((2 <= t <= 4 and a == 0)
                                                 or (t == 5 and a == 1))
                        if E == z == 3 and (t,a) == (3,0):
                            assert all(crossing(edges,M,x) for x in M)
            for x,y in permutations(range(8),2):
                if degree(edges,y) >= 2 or degree(edges,x) == 4:
                    continue
                M = {x,y}
                a = pairs_inside(edges,{y})
                row = (pairs_inside(edges,M), crossing(edges,M,x),
                       crossing(edges,M,y), any(set(p) == M for p in edges))
                assert row in set(refine(t,a)), (edges,x,y,row)
            for m in range(10,17):
                count = sum(any(set(p) <= S for p in edges)
                            for S in map(set,combinations(range(m),4)))
                assert forced(m,t,len(edges)) == count
                assert capacity(m,t) == count + (costs(m)[t] if t != 5 else 0)
    print('All placements of up to three marks on the six pair types checked.')


if __name__ == '__main__':
    check()

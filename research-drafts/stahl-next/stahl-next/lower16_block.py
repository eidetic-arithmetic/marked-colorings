"""Two columns with one extra unit on ten points. See Lower-Seven.md."""
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
from lower16_unit_profiles import rows

if not __debug__:
    raise RuntimeError("Enable assertions")


def verify(sizes):
    # The two blocks containing the distinguished point 0 are first.
    blocks = []
    s = 1
    for i, size in enumerate(sizes):
        stop = s + size - int(i < 2)
        block = set(range(s, stop))
        if i < 2:
            block.add(0)
        blocks.append(block)
        s = stop
    assert s == sum(sizes)-1
    h = s-2-len(blocks)

    def allowed(X):
        return all(not B <= X for B in blocks)

    # At most 8 points are needed unless s is already larger.
    U = range(1, max(8, s))
    ordinary = [set(X) for X in combinations(U, 4) if allowed(set(X))]
    marked = [{0,*X} for X in combinations(U, 3) if allowed({0,*X})]
    if h + max(8-s, 0) < 5:
        assert any(A.isdisjoint(T) for A in ordinary for T in marked)
        return 'split'
    assert h == 5 and s >= 9
    # A disjoint marked neighbor equates the first-column palettes
    # on the two ordinary vertices, and also the second-column palettes.
    for X in ordinary:
        seen = [X]
        for A in seen:
            for T in marked:
                if A.isdisjoint(T):
                    for Y in ordinary:
                        if T.isdisjoint(Y) and Y not in seen:
                            seen.append(Y)
            if any(X.isdisjoint(Y) for Y in seen):
                if any(X.isdisjoint(T) and any(allowed(set(Z))
                       for Z in combinations(sorted(set(range(s))-T), 5))
                       for T in marked):
                    return 'propagate'
    raise AssertionError(sizes)


def main():
    counts = Counter()
    for r in range(2, 6):
        for first in combinations_with_replacement(range(2, 6), 2):
            for last in combinations_with_replacement(range(2, 6), r-2):
                sizes = first+last
                if r+3 <= sum(sizes) <= 11:
                    counts[verify(sizes)] += 1
    print('Two-column assignments', counts)
    # A nonempty row adjacent to another nonempty row has size one.
    assert max(sum(t) for t in product(range(4), repeat=5)
               if all(not (a*b) or a==b==1 for a,b in zip(t,t[1:]+t[:1]))) == 6
    left = [p[:-1] for p in rows(7, 7) if p[-1]>=0 and p[2:4]==(1,0)]
    assert left == [(5,3,1,0,0), (5,3,1,0,1)]
    print('Profiles after the block bound', left)
    assert 5187 - 5*429 - 209 - 8*292 - 468 == 29 < 348-292
    assert 3003 - 5*270 - 125 - 7*180 + 1 - 240 == 29 < 215-180
    assert 5*252 + 3*12 < 3*(2*210 + 84)


if __name__ == '__main__':
    main()

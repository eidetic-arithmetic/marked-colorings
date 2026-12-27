"""Full Johnson paths from transversals. Counterexample in Matching-Paths.md."""
from itertools import combinations, product


WORD = "10011010101000101011101011010001000101101101"


def check():
    ground = frozenset(range(12))
    blocks = [frozenset(range(i, i+6, 2)) for i in (0, 1, 6, 7)]
    patterns = [p for p in product(range(4), repeat=4) if sum(p) == 6]
    assert len(patterns) == len(WORD)
    table = dict(zip(patterns, map(int, WORD)))
    color = {}
    for x in combinations(range(12), 6):
        u = frozenset(x)
        color[u] = table[tuple(len(u & b) for b in blocks)]
    starts = []
    for x in product(range(2), repeat=6):
        s = frozenset(2*i + a for i, a in enumerate(x))
        assert color[s] == 1 - sum(x) % 2 == color[ground-s]
        reached = {s}
        for _ in range(6):
            reached = {v for u in reached for a in u & s for b in ground-u-s
                       if color[v := (u-{a}) | {b}] == color[s]}
        assert bool(reached) == (sum(x) == 3 and 0 < sum(x[:3]) < 3)
        if reached:
            assert reached == {ground-s}
            starts.append(''.join(map(str, x)))
    print(len(starts), *starts)
    assert len(starts) == 18


if __name__ == '__main__':
    check()

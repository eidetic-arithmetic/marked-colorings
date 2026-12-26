"""Three matching averages. Use Python 3 with assertions enabled."""
from collections import Counter
from itertools import combinations

M = tuple((i, i + 5) for i in range(5)) + ((10, 11),)
A = ((0, 1), (2, 8), (3, 7), (4, 10), (5, 9), (6, 11))
B = ((0, 5), (1, 6), (2, 8), (3, 7), (4, 10), (9, 11))
C = ((0, 5), (1, 6), (2, 8), (3, 9), (4, 7), (10, 11))


def survives(site, matching):
    return all(x not in site or y not in site for x, y in matching)


def orbit(site):
    return (sum(x in site and y in site for x, y in M),
            sum(x < 5 for x in site), sum(x >= 10 for x in site))


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    rest = Counter()
    paid = Counter()
    for matching in (A, B, C):
        assert sorted(x for e in matching for x in e) == list(range(12))
    layer = [set(i if i in choice else i + 5 for i in range(5))
             for choice in combinations(range(5), 2)]
    for matching, size, omissions in ((A, 2, 2), (B, 4, 2), (C, 1, 1)):
        keep = [s for s in layer if survives(s, matching)]
        gaps = {edge for edge in matching for s in keep if s.isdisjoint(edge)}
        assert len(keep) == size and len(gaps) == omissions
        print(size, "retained, omissions", sorted(gaps))
    for s in combinations(range(12), 5):
        if survives(s, M):
            continue
        key = orbit(s)
        rest[key] += 1
        paid[key] += sum(w for w, m in ((6, A), (3, B), (2, C)) if survives(s, m))
    assert len(rest) == 16 and sum(rest.values()) == 600
    for k, size in rest.items():
        assert 5 * paid[k] == 12 * size
    print(len(rest), "orbits,", sum(rest.values()), "sites, all ratios 12/5")


if __name__ == "__main__":
    check()

"""Rank certificate for the equality statement in Odd-Split.md."""
from itertools import combinations


def lower(a):
    b = set(a).intersection(range(5))
    if len(b) == 3:
        b.remove(min(b))
    if len(b) == 1:
        b.add(min(set(range(5)).difference(b)))
    return tuple(sorted(b))


def swaps(sites, n):
    for i in range(n-1):
        swap = list(range(n))
        swap[i], swap[i+1] = i+1, i
        yield [sites.index(tuple(sorted(swap[x] for x in a))) for a in sites]


def check():
    source = list(combinations(range(7), 3))
    target = list(combinations(range(5), 2))
    f = [target.index(lower(a)) for a in source]
    assert all(not set(source[i]).isdisjoint(source[j])
               or set(target[f[i]]).isdisjoint(target[f[j]])
               for i in range(35) for j in range(35))

    source_swaps = list(swaps(source, 7))
    target_swaps = list(swaps(target, 5))
    basis = {}
    queue = [f]
    for g in queue:
        # Each g is an actual relabeling. Expand only independent rows.
        row = sum(1 << (10*i + j) for i, j in enumerate(g))
        while row:
            pivot = row.bit_length()-1
            if pivot not in basis:
                basis[pivot] = row
                queue.extend([g[i] for i in p] for p in source_swaps)
                queue.extend([p[j] for j in g] for p in target_swaps)
                break
            row ^= basis[pivot]
    assert len(basis) == 1 + 35*9
    print("orbit rank over F2", len(basis))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()

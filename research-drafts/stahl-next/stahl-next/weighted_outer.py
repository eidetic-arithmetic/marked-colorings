"""Two colors on the four-sets of nine points. See Weighted-Outer.md."""
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Assertions required")


def costs(a, b):
    """Available color masks at complementary sites."""
    empty = int(not (a | b))
    same = int(a == b and a in (1, 2))
    missing = int(not a) + int(not b) + same
    return missing, 3*missing-empty, 3*missing-same


def check_shifts():
    masks = range(4)
    for a, b, c, d in product(masks, repeat=4):
        if (a | c) == c and (b | d) == d:
            assert all(u >= v for u, v in zip(costs(a,b), costs(c,d)))
        # The first and third sites exchange, as do their complements.
        x = (a | c) & 1 | (a & c) & 2
        y = (b | d) & 2 | (b & d) & 1
        z = (a & c) & 1 | (a | c) & 2
        w = (b & d) & 2 | (b | d) & 1
        for p, q, r, s in zip(costs(a,b), costs(c,d), costs(x,y), costs(z,w)):
            assert p + q >= r + s


def ideals():
    triples = list(combinations(range(8), 3))
    up = [sum(1 << j for j, b in enumerate(triples)
              if all(x <= y for x, y in zip(a, b))) for a in triples]

    def generate(left, chosen):
        if not left:
            yield chosen
            return
        bit = left & -left
        yield from generate(left ^ bit, chosen | bit)
        yield from generate(left & ~up[bit.bit_length()-1], chosen)

    return triples, list(generate((1 << len(triples))-1, 0))


def check_ideals():
    triples, families = ideals()
    assert len(families) == 2431
    outer = list(map(frozenset, combinations(range(8), 4)))
    assert all(not x & y for x, y in zip(outer, reversed(outer)))
    disjoint = [sum(1 << j for j, b in enumerate(triples) if a.isdisjoint(b))
                for a in outer]

    def data(mask):
        a = sum(1 << j for j in range(35) if not mask & disjoint[j])
        b = sum(1 << j for j in range(35) if not mask & disjoint[69-j])
        return mask, mask.bit_count(), a, b

    reverse = [triples.index(tuple(7-x for x in reversed(a))) for a in triples]
    red = [data(mask) for mask in families]
    blue = [data(sum(1 << reverse[j] for j in range(56) if mask >> j & 1))
            for mask in families]
    checked = 0
    for r, nr, a, b in red:
        for g, ng, c, d in blue:
            if r & g:
                continue
            checked += 1
            left, right = a | c, b | d
            empty = 35 - (left | right).bit_count()
            same = (left & right & ~((a & d) | (b & c))).bit_count()
            loss = 56-nr-ng + 70-left.bit_count()-right.bit_count() + same
            assert loss >= 30
            assert 3*loss-empty >= 90
            assert (loss, empty) != (31, 3)
            assert 3*loss-min(12, same) >= 90
            if min(nr, ng) <= 3 or nr+ng < 56:
                assert 3*loss-min(15, same) >= 90
    assert checked == 1780179
    print("ideal pairs", checked)


def check_covers():
    sides = [range(4),range(4,8)]
    edges = list(product(*sides))
    # Each cover is specified by the edges that it misses.
    missed = [sum(1 << j for j, (x,y) in enumerate(edges) if x not in a and y not in a)
              for a in combinations(range(8),4)]
    best = 0
    for h in combinations(range(16),11):
        mask = sum(1 << j for j in h)
        best = max(best, sum(not x & mask for x in missed))
    assert best == 6
    print("maximum covers for a bipartition", best)


if __name__ == "__main__":
    check_shifts()
    check_ideals()
    check_covers()

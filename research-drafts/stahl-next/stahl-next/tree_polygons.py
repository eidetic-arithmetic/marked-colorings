"""Replay the oriented boundary identity in Tree-Polygons.md at k=2,3.

Nick Etz and Jason Gray, with OpenAI assistance.
"""

from collections import Counter
from itertools import combinations, permutations


def check(k):
    length = 2*k + 1
    slots = length - 2
    universe = (1 << (length+1)) - 1
    leaves = range(1, length+1)
    coefficients = Counter()

    def visits(edges):
        # Vertex 0 is p. Edges go from parent to child.
        parity = 0
        equations = []
        for i, j in edges:
            equations.append((i, j, 1 ^ ((parity >> i ^ parity >> j) & 1)))
            parity ^= (1 << i) | (1 << j)
        assert parity == universe
        bits = {0: 0}
        for i, j, value in sorted(equations):
            assert j not in bits and i in bits
            bits[j] = bits[i] ^ value
        start = sum(bits[i] << i for i in range(length+1))
        x, word = start, []
        for i, j in edges:
            assert (x >> i ^ x >> j) & 1
            label = (x if x & 1 else universe-x) >> 1
            assert label.bit_count() == k
            word.append(label)
            x ^= (1 << i) | (1 << j)
        assert x == universe-start
        return word

    def arc(x, y, multiplicity=1):
        assert len(x) == len(y) == slots
        i, = [i for i in range(slots) if x[i] != y[i]]
        assert (x[i] ^ y[i]).bit_count() == 2
        # Cut at the distinguished slot. Reversing an arc negates it.
        key = min(x[i], y[i]), max(x[i], y[i]), tuple(x[i+1:] + x[:i])
        coefficients[key] += multiplicity if x[i] < y[i] else -multiplicity

    for tail in permutations(range(2, length+1)):
        word = visits([(0, i) for i in (1,) + tail]) * 2
        for i in range(length):
            rest = word[i+3:i+length]
            arc([word[i+2]] + rest, [word[i]] + rest, slots)
    polygon_arcs = len(coefficients)

    counts = Counter()
    for q in leaves:
        for u, v in combinations(set(leaves) - {q}, 2):
            others = [(0, i) for i in set(leaves) - {q, u, v}]
            direct = [(q, u), (q, v)]
            for tail in permutations(direct + others):
                edges = [(0, q)] + list(tail)
                word = visits(edges)

                def vertex(x, y):
                    result = []
                    ends = iter((x, y))
                    for i, (a, _) in enumerate(edges):
                        if a == 0:
                            result.append(word[(i+1) % length])
                        elif next(ends) == 0:
                            result[-1] = word[(i+1) % length]
                    return result

                a, b, c = vertex(0, 0), vertex(1, 1), vertex(0, 1)
                arc(b, c)
                arc(c, a)
                if abs(edges.index(direct[0]) - edges.index(direct[1])) == 1:
                    arc(a, b)
                    counts["triangles"] += 1
                else:
                    d = vertex(1, 0)
                    arc(a, d)
                    arc(d, b)
                    counts["squares"] += 1

    assert not any(coefficients.values())
    print(k, polygon_arcs, counts["triangles"], counts["squares"], len(coefficients))


if __name__ == "__main__":
    for rank in (2, 3):
        check(rank)

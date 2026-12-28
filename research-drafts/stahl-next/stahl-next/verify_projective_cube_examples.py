#!/usr/bin/env python3
"""Integer checks of the five-cube failures and Petersen rays."""

import json
from collections import Counter
from itertools import combinations
from pathlib import Path

from projective_cube_dd import dot, projective_data, rank_profile

HERE = Path(__file__).parent


def cube_edges(d):
    full = (1 << d) - 1

    def canon(x):
        return min(x, x ^ full)

    edges = sorted(
        {
            (*sorted((canon(x), canon(x ^ (1 << i)))), i)
            for i in range(d)
            for x in range(1 << (d - 1))
        }
    )
    return canon, edges


def coordinate_rows(d, edges):
    return [tuple(int(i == j) for a, b, i in edges) for j in range(d)]


def deletion(row, d, direction, edges):
    can, smaller = cube_edges(d - 1)
    order = {e: i for i, e in enumerate(smaller)}
    output = [0] * len(smaller)

    def delete(x):
        return can(((x >> (direction + 1)) << direction) | (x & ((1 << direction) - 1)))

    for (a, b, i), w in zip(edges, row):
        if i != direction:
            ends = sorted((delete(a), delete(a ^ (1 << i))))
            output[order[(*ends, i - int(i > direction))]] += w
    return output


def local_counterexample():
    data = json.loads((HERE / "projective-cube-five-local-projection.json").read_text())
    row = data["row"]
    _, E, C, _ = projective_data(5)
    assert data["d"] == 5 and data["R"] == 2 and E == list(map(tuple, data["edges"]))
    assert len(row) == len(E) and row.count(1) == 10 and row.count(0) == 30
    D = coordinate_rows(5, E)
    assert [dot(row, d) for d in D] == [2] * 5
    tested = set()
    for i in range(5):
        point = sum(1 << v for v in range(16) if v >> i & 1)
        for size in (1, 2):
            for group in combinations(range(16), size):
                signing = point ^ sum(1 << v for v in group)
                if signing & 1:
                    signing ^= 65535
                tested.add(signing // 2)
    assert len(tested) == 680
    assert all(dot(row, C[j]) >= 2 for j in tested)
    assert dot(row, C[14 // 2]) == 0
    _, E4, C4, _ = projective_data(4)
    for j in range(5):
        projected = deletion(row, 5, j, E)
        assert all(dot(d, projected) == 2 for d in coordinate_rows(4, E4))
        assert all(dot(s, projected) >= 2 for s in C4)
    print(
        "d=5: 680 local cuts and all five projections pass at R=2; signing 14 pays 0."
    )


def petersen(block_sizes):
    d = sum(block_sizes)
    assert len(block_sizes) == 5 and min(block_sizes) >= 1
    can, edges = cube_edges(d)
    edge_id = {edge: i for i, edge in enumerate(edges)}
    blocks = []
    first = 0
    for size in block_sizes:
        blocks.append(list(range(first, first + size)))
        first += size
    full = (1 << d) - 1
    exterior = [frozenset((i, (i + 1) % 5)) for i in range(5)]
    spokes = [frozenset((i, (i + 2) % 5)) for i in range(5)]
    matching = {frozenset((exterior[i], spokes[(i + 2) % 5])) for i in range(5)}
    row = [0] * len(edges)
    for A, B in combinations(exterior + spokes, 2):
        if A & B:
            continue
        direction = next(iter(set(range(5)) - A - B))
        a = sum(1 << i for j in A for i in blocks[j])
        b = sum(1 << i for j in B for i in blocks[j])
        weight = 1 + (frozenset((A, B)) in matching)
        for coordinate in blocks[direction]:
            nxt = a ^ (1 << coordinate)
            edge = edge_id[(*sorted((can(a), can(nxt))), coordinate)]
            assert row[edge] == 0
            row[edge] = weight
            a = nxt
        assert a == b ^ full
    return edges, row


def verify_petersen(block_sizes):
    d = sum(block_sizes)
    E, row = petersen(block_sizes)
    assert [dot(row, c) for c in coordinate_rows(d, E)] == [4] * d
    support = [e for e, w in zip(E, row) if w]
    values = [w for w in row if w]
    assert len(support) == 3 * d
    vertices = sorted({v for a, b, i in support for v in (a, b)})
    index = {v: i for i, v in enumerate(vertices)}
    tight = []
    D = coordinate_rows(d, support)
    for j in range(1, d):
        tight.append(tuple(x - y for x, y in zip(D[j], D[0])))
    tight_count = 0
    for s in range(0, 1 << len(vertices), 2):
        paid = [
            ((s >> index[a]) ^ (s >> index[b]) ^ (i == d - 1)) & 1
            for a, b, i in support
        ]
        cost = dot(paid, values)
        assert cost >= 4
        if cost == 4:
            tight.append(tuple(x - y for x, y in zip(paid, D[0])))
            tight_count += 1
    assert len(rank_profile(tight)[0]) == len(support) - 1
    print(
        f"d={d}: support={len(support)} vertices={len(vertices)} R=4 "
        f"tight_signings={tight_count} rank={len(support) - 1}"
    )
    if d == 5:
        _, E4 = cube_edges(4)
        for i in range(5):
            projected = deletion(row, d, i, E)
            deg = Counter(x for (a, b, j), w in zip(E4, projected) if w for x in (a, b))
            assert sorted(deg.values()) == [3] * 4 + [4] * 3
        print("Every d=5 projection has 12 edges and is not extreme in d=4.")


if __name__ == "__main__":
    local_counterexample()
    verify_petersen((1, 1, 1, 1, 1))
    verify_petersen((2, 1, 1, 1, 1))
    verify_petersen((2, 2, 1, 1, 1))

#!/usr/bin/env python3
"""Integer double description for the d=4 projective-cube cone."""

from collections import Counter
from itertools import permutations
from math import gcd


def primitive(row):
    content = gcd(*row)
    return tuple(value // content for value in row) if content else tuple(row)


def projective_data(d):
    ground = (1 << d) - 1

    def canonical(x):
        return min(x, x ^ ground)

    edges = sorted(
        {
            (*sorted((canonical(x), canonical(x ^ (1 << i)))), i)
            for i in range(d)
            for x in range(ground + 1)
        }
    )
    edge_id = {edge: i for i, edge in enumerate(edges)}
    signings = [
        tuple(((s >> a) ^ (s >> b) ^ (i == d - 1)) & 1 for a, b, i in edges)
        for s in range(0, 1 << (1 << (d - 1)), 2)
    ]
    geodesics = set()
    for start in range(1 << (d - 1)):
        for order in permutations(range(d)):
            path = [0] * len(edges)
            vertex = start
            for i in order:
                target = canonical(vertex ^ (1 << i))
                path[edge_id[(*sorted((vertex, target)), i)]] = 1
                vertex = target
            assert vertex == start
            geodesics.add(tuple(path))
    return canonical, edges, signings, sorted(geodesics)


def orbit(row, d, canonical, edges):
    output = set()
    for order in permutations(range(d)):
        for translate in range(1 << (d - 1)):

            def image(x):
                value = sum(1 << order[i] for i in range(d) if x >> i & 1)
                return canonical(value ^ translate)

            renamed = {
                (*sorted((image(a), image(b))), order[i]): v
                for (a, b, i), v in zip(edges, row)
            }
            output.add(tuple(renamed[edge] for edge in edges))
    return sorted(output)


def dot(first, second):
    return sum(x * y for x, y in zip(first, second))


def rank_profile(rows):
    basis = {}
    selected = []
    for i, entry in enumerate(rows):
        row = tuple(entry)
        for j, previous in sorted(basis.items()):
            if row[j]:
                row = primitive(
                    tuple(previous[j] * x - row[j] * y for x, y in zip(row, previous))
                )
        if not any(row):
            continue
        pivot = next(j for j, value in enumerate(row) if value)
        basis[pivot] = row
        selected.append(i)
    return selected, sorted(basis)


def determinant(matrix):
    """Fraction-free Bareiss elimination."""
    A = [list(row) for row in matrix]
    size = len(A)
    if size == 0:
        return 1
    sign, previous = 1, 1
    for k in range(size - 1):
        pivot = next((i for i in range(k, size) if A[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            A[k], A[pivot] = A[pivot], A[k]
            sign = -sign
        for i in range(k + 1, size):
            for j in range(k + 1, size):
                A[i][j], residue = divmod(
                    A[i][j] * A[k][k] - A[i][k] * A[k][j], previous
                )
                assert residue == 0
            A[i][k] = 0
        previous = A[k][k]
    return sign * A[-1][-1]


def initial_dual(candidates):
    selected, pivots = rank_profile(candidates)
    matrix = [tuple(candidates[i][j] for j in pivots) for i in selected]
    det = determinant(matrix)
    assert det != 0
    restricted = [tuple(row[j] for j in pivots) for row in candidates]
    evaluations = []
    for i in range(len(pivots)):
        dual = []
        for j in range(len(pivots)):
            minor = [row[:j] + row[j + 1 :] for k, row in enumerate(matrix) if k != i]
            sign = -1 if (i + j) % 2 else 1
            dual.append((1 if det > 0 else -1) * sign * determinant(minor))
        row = primitive(tuple(dot(dual, point) for point in restricted))
        assert [row[k] > 0 for k in selected] == [k == i for k in range(len(pivots))]
        assert all(row[k] == 0 for j, k in enumerate(selected) if i != j)
        evaluations.append((row, 1 << selected[i]))
    return selected, evaluations


def adjacent(pos, neg, support_groups):
    """No third old extreme ray lies in the smallest common face."""
    face = pos | neg
    seen = 0
    for support, count in support_groups:
        if not support & ~face:
            seen += count
            if seen > 2:
                return False
    return True


def double_description(candidates):
    basis, rays = initial_dual(candidates)
    todo = set(range(len(candidates))) - set(basis)
    comparisons = 0
    peak = len(rays)
    while todo:
        # The order only affects the number of intermediate inequalities.
        def score(i):
            signs = Counter((row[i] > 0) - (row[i] < 0) for row, _ in rays)
            return (signs[-1] * signs[1], signs[-1], i)

        col = min(todo, key=score)
        todo.remove(col)
        pos = [(row, mask) for row, mask in rays if row[col] > 0]
        neg = [(row, mask) for row, mask in rays if row[col] < 0]
        unchanged = {row: mask for row, mask in rays if row[col] == 0}
        unchanged.update((row, mask | (1 << col)) for row, mask in pos)
        groups = list(Counter(mask for _, mask in rays).items())
        for a, A in pos:
            for b, B in neg:
                comparisons += 1
                if adjacent(A, B, groups):
                    joined = primitive(
                        tuple(a[col] * y - b[col] * x for x, y in zip(a, b))
                    )
                    assert joined[col] == 0
                    unchanged[joined] = A | B
        rays = sorted(unchanged.items())
        peak = max(peak, len(rays))
        print(
            f"insert {col:2d}, left={len(todo):2d}, pairs={len(pos) * len(neg):5d}, "
            f"rays={len(rays):4d}",
            flush=True,
        )
    print(f"rank={len(basis)} peak={peak} adjacency_tests={comparisons}", flush=True)
    return {row for row, _ in rays}


def check_four():
    d = 4
    canonical, edges, signings, paths = projective_data(d)
    seed = (2, 1, 1, 0, 1, 0, 1, 0, 2, 1, 1, 2, 1, 1, 1, 1)
    pentagons = orbit(seed, d, canonical, edges)
    assert len(edges) == 16 and len(paths) == 24 and len(pentagons) == 32
    candidates = paths + pentagons
    # Switch vertices so doubled edges are positive and single edges negative.
    switch = (0, 0, 1, 1, 1, 0, 0, 1)
    collapsed = (0, 0, 1, 2, 3, 1, 4, 2)
    assert {(a, b) for (a, b, i), w in zip(edges, seed) if w == 2} == {
        (0, 1),
        (2, 5),
        (3, 7),
    }
    assert all(
        (switch[a] ^ switch[b] ^ (i == d - 1)) == (w == 1)
        for (a, b, i), w in zip(edges, seed)
        if w
    )
    assert sorted(
        tuple(sorted((collapsed[a], collapsed[b])))
        for (a, b, i), w in zip(edges, seed)
        if w == 1
    ) == [(a, b) for a in range(5) for b in range(a + 1, 5)]

    def load(point):
        result = [
            sum(point[j] for j, (_, _, k) in enumerate(edges) if i == k)
            for i in range(d)
        ]
        assert len(set(result)) == 1
        return result[0]

    loads = [load(point) for point in candidates]
    assert loads == [1] * len(paths) + [4] * len(pentagons)
    ordinary = {
        primitive(tuple(row[i] for row in candidates)) for i in range(len(edges))
    }
    assignment = {
        primitive(tuple(dot(bits, row) - load for row, load in zip(candidates, loads)))
        for bits in signings
    }
    assignment.discard((0,) * len(candidates))
    known = ordinary | assignment
    assert all(all(value >= 0 for value in inequality) for inequality in known)
    description = double_description(candidates)
    if not description <= known:
        print("missing dual rays:", sorted(description - known))
        raise AssertionError("the proposed rays do not generate the cone")
    rank = len(rank_profile(candidates)[0])
    assert rank == len(edges) - d + 1
    for i in range(len(candidates)):
        active = [inequality for inequality in known if inequality[i] == 0]
        assert len(rank_profile(active)[0]) == rank - 1
    short = {bits for bits in signings if sum(bits) == 6}
    single_flips = set()
    double_flips = set()

    def normalize(signing):
        return signing ^ 255 if signing & 1 else signing

    for direction in range(d):
        coordinate = sum(1 << a for a in range(8) if a >> direction & 1)
        single_flips.update(normalize(coordinate ^ (1 << a)) for a in range(8))
        double_flips.update(
            normalize(coordinate ^ (1 << a) ^ (1 << b))
            for a, b, i in edges
            if i != direction
        )
    assert len(single_flips) == 32 and len(double_flips) == 16
    assert single_flips.isdisjoint(double_flips)
    assert {signings[s // 2] for s in single_flips | double_flips} == short
    facets_from_six = {
        primitive(tuple(dot(bits, row) - R for row, R in zip(candidates, loads)))
        for bits in short
    }
    assert description & assignment == facets_from_six
    unclassified = short.copy()
    sizes = []
    while unclassified:
        group = set(orbit(min(unclassified), d, canonical, edges))
        assert group <= unclassified
        sizes.append(len(group))
        unclassified -= group
    assert sorted(sizes) == [16, 32]
    print(
        f"exact: {len(paths)} geodesics, {len(pentagons)} split K5 rays; "
        f"{len(description)} facets ({len(description & ordinary)} coordinate, "
        f"{len(description & assignment)} assignment)",
        flush=True,
    )


if __name__ == "__main__":
    check_four()

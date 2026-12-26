"""Retained marked rank-four profiles at a fixed budget of 29 losses."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb
from pathlib import Path
import sys

from crossing_degree import degree_bounds
from four import forced, lower, pieces
from pair_layers import graph_bound, groups, triple_excess
from radius_core import separated
from retained_pairs import cap


def retained_profiles(m, weight, support, marked_hm):
    """Use only the original pairs still present. Each marked center is optional."""
    u = m - support
    ordinary_sites = comb(u, 4)
    demand = comb(m, 4) + weight * comb(m - 1, 3)
    for regular in combinations_with_replacement((0, 1, 2, 3, 5), m - 7 + weight - marked_hm):
        counts = Counter(regular + (4,) * marked_hm)
        budget = 29 - demand + sum(cap(m, t) * count for t, count in counts.items())
        if budget < 0:
            continue
        data = [groups(m, support, t, count) for t, count in counts.items()]
        for parts in product(*data):
            if sum(part[0] for part in parts) > u:
                continue
            waste = max(0, sum(part[9] for part in parts) - 3 * comb(u, 2))
            crossing = []
            for mark in range(support):
                charge = sum(part[7 + mark] for part in parts) - (1 + weight // support) * comb(u, 3)
                degrees = tuple(sorted(g for part in parts for g in part[4 + mark]))
                crossing.append(degrees)
                if support == weight:
                    charge = max(charge, triple_excess(u, degrees))
                waste += max(charge, 0)
            if waste > budget or (weight == 1 and sum(crossing[0]) > u):
                continue
            ordinary = tuple(sorted((v for part in parts for v in part[3]), reverse=True))
            upper = ordinary_sites - sum(part[6] for part in parts) + budget - waste
            if graph_bound(u, ordinary) <= upper:
                yield ordinary, upper, budget, waste, crossing, tuple(counts), parts


def crossing_upper(u, profile):
    ordinary, upper, budget, waste, crossing, types, parts = profile
    degrees = crossing[0]
    crossing_points = sum(degrees)
    edges = sum(min(3, t) for t in ordinary)
    crossing_edges = sum((part[4].count(1) * (t - 1) if t != 5 else len(part[4]))
                         for t, part in zip(types, parts) if part[4])
    base = sum(a * b * c for a, b, c in combinations(degrees, 3))
    rate = max(0, min(u - 2, 2 * (crossing_points - max(degrees, default=0))) - 2)
    best = -1
    for smallest_sum, lower in degree_bounds(u, edges, crossing_points):
        extra = (rate * max(0, smallest_sum - 2 * crossing_edges) + 1) // 2
        new_waste = max(waste, base + extra)
        new_upper = upper + waste - new_waste
        if new_waste <= budget and lower <= new_upper:
            best = max(best, new_upper)
    return best


def graph_queries(weight):
    queries = {}
    orders = range(14, 21) if weight == 1 else range(13, 19)
    for m in orders:
        for support in range(1, weight + 1):
            for marked_hm in range(support + 1):
                if weight == 2 and m == 13 and marked_hm:
                    continue
                count = 0
                for profile in retained_profiles(m, weight, support, marked_hm):
                    ordinary, upper = profile[:2]
                    if weight == 1 and m == 14:
                        upper = crossing_upper(m - 1, profile)
                        if upper < graph_bound(m - 1, ordinary):
                            continue
                    key = (m - support, ordinary)
                    queries[key] = max(queries.get(key, -1), upper)
                    count += 1
                print(m, weight, support, marked_hm, count, flush=True)
    return queries


def check_original_order(weight):
    def raw_shortfall(n, w):
        star_size = comb(n - 1, 3)
        hm_size = star_size - comb(n - 5, 3) + 1
        return comb(n, 4) + w * star_size - (n - 7 + w) * hm_size - 26

    differences = [raw_shortfall(n, 0) for n in range(37, 42)]
    while differences:
        assert differences[0] > 0
        differences = [b - a for a, b in zip(differences, differences[1:])]
    maximum_order = 20 if weight == 1 else 19
    for n in range(maximum_order + 1, 37):
        if raw_shortfall(n, weight) <= 0:
            assert all(separated(n, weight, support) for support in range(1, weight + 1))
    print('Original order at most', maximum_order, 'for weight', weight)


def check_order_19_two_units():
    assert separated(19, 2, 1)
    n, u, names = 19, 17, 14
    demand = comb(n, 4) + 2 * comb(n - 1, 3)
    marked_demand = demand - comb(u, 4)

    def ordinary_group(t, count):
        allowed = (0, 1, 3) if t == 5 else sorted({0} | set(range(max(0, t - 2), t + 1)))
        return {(tuple(sorted(s for a in distribution for s in pieces(t, a))),
                 sum(forced(u, t, a) for a in distribution))
                for distribution in combinations_with_replacement(allowed, count)}

    cached_groups = {}
    type_profiles, placements = 0, 0
    for types in combinations_with_replacement(range(6), names):
        if types.count(4) >= 12:
            continue
        capacity = sum(cap(n, t) for t in types)
        if capacity + 26 < demand:
            continue
        relative_pairs = tuple((t, 3 if t == 5 else t) for t in types)
        extra = capacity - sum(forced(n, t, a) for t, a in relative_pairs)
        full_graph = tuple(sorted(s for t, a in relative_pairs for s in pieces(t, a)))
        if lower(n, full_graph) > extra + 26:
            continue
        type_profiles += 1
        data = []
        for key in Counter(types).items():
            if key not in cached_groups:
                cached_groups[key] = ordinary_group(*key)
            data.append(cached_groups[key])
        for rows in product(*data):
            ordinary_members = sum(row[1] for row in rows)
            upper = 26 + min(extra, capacity - ordinary_members - marked_demand)
            if upper < 0:
                continue
            placements += 1
            graph = tuple(sorted(s for row in rows for s in row[0]))
            assert lower(u, graph) > upper, (types, graph, upper)
    assert (type_profiles, placements) == (419, 6640590)
    print('Order 19 and two units require at least 12 Hilton–Milner classes')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    weight = int(sys.argv[1])
    assert weight in (1, 2)
    check_original_order(weight)
    if weight == 2:
        check_order_19_two_units()
    queries = graph_queries(weight)
    assert Counter(u for u, _ in queries) == ({13: 23, 14: 24} if weight == 1 else {12: 15})
    print('Ordinary graph queries', Counter(u for u, _ in queries))
    with Path(sys.argv[2]).open('w', encoding='ascii') as output:
        for (u, ordinary), upper in sorted(queries.items()):
            print(u, ''.join(map(str, ordinary)), upper, file=output)

#!/usr/bin/env python3
"""Exact finite checks of dual_limits.tex, without optimization software."""

from fractions import Fraction
from itertools import combinations
import json
from math import comb


def partitions(total, largest=None):
    if total == 0:
        yield ()
        return
    ceiling = total if largest is None else min(total, largest)
    for first in range(ceiling, 0, -1):
        for tail in partitions(total - first, first):
            yield (first,) + tail


def template_probabilities(n):
    A = comb(n - 1, 3)
    V0 = comb(n - 1, 4)
    M = A - comb(n - 5, 3) + 1
    K = M - comb(n - 6, 2) + 1
    center = 1
    hm_block = sum(1 << i for i in (1, 2, 3, 4))
    core = sum(1 << i for i in (1, 2, 3))
    pages = sum(1 << i for i in (4, 5))
    triple = center | pages
    hm_size = hm_degree = j2_size = j2_degree = 0
    for subset in combinations(range(n), 4):
        mask = sum(1 << i for i in subset)
        is_hm = mask == hm_block or bool(mask & center and mask & hm_block)
        is_j2 = (
            (mask & core == core and bool(mask & pages))
            or mask & triple == triple
            or bool(mask & center and mask & core)
        )
        hm_size += is_hm
        hm_degree += bool(is_hm and mask & center)
        j2_size += is_j2
        j2_degree += bool(is_j2 and mask & center)
    assert (hm_size, hm_degree, j2_size, j2_degree) == (M, M - 1, K, K - 2)
    rH = Fraction(hm_degree, A)
    sH = Fraction(hm_size - hm_degree, V0)
    rJ = Fraction(j2_degree, A)
    sJ = Fraction(j2_size - j2_degree, V0)
    assert sH == Fraction(1, V0) and sJ == Fraction(2, V0)
    return A, V0, M, K, rH, sH, rJ, sJ


def main():
    checked_parameters = checked_partitions = checked_vertex_orbits = 0
    rows = []
    for n in range(11, 33):
        A, V0, M, K, rH, sH, rJ, sJ = template_probabilities(n)
        N = comb(n, 4)
        D = A - M
        gap = M - K
        assert N - A == V0
        U = ((3 * n - 28) * A) // (4 * D)
        max_E = U + 7 - n
        assert 1 <= max_E <= 5
        for E in range(1, max_E + 1):
            b = n + E - 7
            demand = N + E * A
            assert b <= 26
            max_c = min(b, (b * M - demand) // gap)
            assert max_c >= 0
            rows.append({"n": n, "E": E, "b": b, "scalar_feasible_c": [0, max_c]})
            for c in range(b + 1):
                h = b - c
                capacity = h * M + c * K
                if capacity < demand:
                    assert c > max_c
                    continue
                checked_parameters += 1
                assert c <= max_c
                delta = Fraction(capacity - demand, N)
                u = h * sH + c * sJ
                kappa = (1 + delta - u) / 4
                W = h * (rH - sH) + c * (rJ - sJ)
                assert h + 2 * c < V0
                assert delta >= 0 and kappa > 0
                assert W == E + n * kappa > 0
                for marks in partitions(E):
                    checked_partitions += 1
                    support = len(marks)
                    p = [(mark + kappa) / W for mark in marks]
                    p0 = kappa / W
                    assert all(x > 0 for x in p) and p0 > 0
                    assert sum(p) + (n - support) * p0 == 1
                    total_expected = Fraction(0)
                    total_vertices = 0
                    for marked_count in range(min(4, support) + 1):
                        unmarked_count = 4 - marked_count
                        if unmarked_count > n - support:
                            continue
                        multiplicity = comb(n - support, unmarked_count)
                        for chosen in combinations(range(support), marked_count):
                            checked_vertex_orbits += 1
                            center_mass = sum(p[i] for i in chosen) + unmarked_count * p0
                            expected = (
                                h * (sH + (rH - sH) * center_mass)
                                + c * (sJ + (rJ - sJ) * center_mass)
                            )
                            target = 1 + sum(marks[i] for i in chosen)
                            assert expected == target + delta >= target
                            total_expected += multiplicity * expected
                            total_vertices += multiplicity
                    assert total_vertices == N
                    assert total_expected == capacity
    print(json.dumps({
        "status": "verified",
        "ground_sizes": [11, 32],
        "canonical_template_censuses": 22,
        "scalar_feasible_parameter_triples": checked_parameters,
        "mark_partition_instances": checked_partitions,
        "marked_vertex_orbits": checked_vertex_orbits,
        "rows": rows,
    }, indent=2))


if __name__ == "__main__":
    main()

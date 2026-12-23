#!/usr/bin/env python3
"""Exact finite certificate for four_families.tex; standard library only.

This checks the cyclic-stability orbit census, all joint probabilities,
and the rational contradiction. Schrijver's and EKR's theorems and the
written signed-profile argument are mathematical inputs, not solver claims.
"""

from fractions import Fraction
from itertools import combinations
import json
from math import comb


def rotate(subset, amount):
    return frozenset((x + amount) % 10 for x in subset)


def main():
    ground = range(10)
    stable = {
        frozenset(s)
        for s in combinations(ground, 4)
        if all((a - b) % 10 not in (1, 9) for a, b in combinations(s, 2))
    }
    representatives = [
        frozenset((0, 2, 4, 6)),
        frozenset((0, 2, 4, 7)),
        frozenset((0, 2, 5, 7)),
    ]
    orbit_sizes = (10, 10, 5)
    expected_profiles = (
        (6, 6, 6, 6, 1),
        (4, 8, 8, 4, 1),
        (4, 8, 8, 4, 1),
    )
    orbits = [
        {rotate(rep, r) for r in range(m)}
        for rep, m in zip(representatives, orbit_sizes)
    ]
    assert tuple(map(len, orbits)) == orbit_sizes
    assert all(not a & b for a, b in combinations(orbits, 2))
    assert set().union(*orbits) == stable
    assert len(stable) == 25

    # Direct enumeration and the compact rotation formula are independent
    # ways to construct each row of the table.
    profiles = []
    for a in representatives:
        direct = tuple(sum(len(a & b) == j for b in stable) for j in range(5))
        rotation_formula = tuple(
            sum(
                len(a & rotate(b, r)) == j
                for b, m in zip(representatives, orbit_sizes)
                for r in range(m)
            )
            for j in range(5)
        )
        assert direct == rotation_formula
        profiles.append(direct)
    assert tuple(profiles) == expected_profiles

    ordered_pairs = tuple(
        sum(len(a & b) == j for a in stable for b in stable) for j in range(4)
    )
    orbit_pairs = tuple(
        sum(m * row[j] for m, row in zip(orbit_sizes, profiles))
        for j in range(4)
    )
    assert ordered_pairs == orbit_pairs == (120, 180, 180, 120)
    denominators = tuple(comb(10, 4) * comb(4, j) * comb(6, 4 - j) for j in range(4))
    probabilities = tuple(Fraction(a, b) for a, b in zip(ordered_pairs, denominators))
    assert probabilities == (
        Fraction(4, 105), Fraction(3, 280), Fraction(1, 105), Fraction(1, 42)
    )
    one_probability = Fraction(len(stable), comb(10, 4))
    expectation = 9 * one_probability
    lower = 9 * 8 * min(probabilities)
    upper_if_always_hit = 9 * (expectation - 1)
    assert lower - upper_if_always_hit == Fraction(3, 70) > 0

    # Incidence contradictions in the two nonzero signed-profile branches.
    assert comb(10, 4) + comb(9, 3) == 294 > 3 * comb(9, 3) + 9 == 261
    assert comb(9, 4) + comb(8, 3) == 182 > 3 * comb(8, 3) + 9 == 177
    print(json.dumps({
        "status": "verified",
        "stable_vertices": len(stable),
        "representatives": [sorted(s) for s in representatives],
        "orbit_sizes": orbit_sizes,
        "intersection_profiles": profiles,
        "ordered_distinct_pairs": ordered_pairs,
        "pair_denominators": denominators,
        "joint_probabilities": [str(p) for p in probabilities],
        "one_vertex_probability": str(one_probability),
        "nine_deletions_expectation": str(expectation),
        "second_factorial_moment_lower": str(lower),
        "always_hit_upper": str(upper_if_always_hit),
        "contradiction_gap": str(lower - upper_if_always_hit),
        "signed_profile_incidence_contradictions": [[294, 261], [182, 177]],
    }, indent=2))


if __name__ == "__main__":
    main()

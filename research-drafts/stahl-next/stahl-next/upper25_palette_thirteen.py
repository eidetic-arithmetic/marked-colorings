"""Palette tests for thirteen ordinary points with disjoint projections."""

from itertools import combinations, combinations_with_replacement, permutations

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from upper25_palette_growth import candidates


X, Y = 12, 11
GROUND = frozenset(range(13))
PARTNER = frozenset((X, Y))
OFF_X = GROUND - {X}
SITES = tuple(map(frozenset, combinations(range(13), 5)))
OTHER_ROWS = tuple(map(frozenset, combinations(sorted(GROUND - PARTNER), 4)))
OTHER_PAIRS = tuple(map(frozenset, combinations(sorted(GROUND - PARTNER), 2)))
SMALL_PAIRS = tuple(combinations(range(4), 2))


def verify_degrees():
    exact = {(2, 0, 4, (5, 5, 5, 5))}
    assert set(candidates(12, 3, 0)) == exact
    assert set(candidates(12, 3, 1)) == exact | {
        (2, 0, 4, (4, 5, 5, 5)),
        (2, 1, 3, (5, 5, 5, 5)),
    }
    assert set(candidates(13, 3, 1)) == {(2, 0, 5, (5, 5, 5, 5))}


def allocations(total, slots):
    if slots == 1:
        yield (total,)
        return
    for count in range(total + 1):
        for rest in allocations(total - count, slots - 1):
            yield (count,) + rest


def profiles():
    """Four one-site colors, modulo permutations of their names."""
    labels = range(4)
    relabelings = tuple(permutations(labels))
    seen = set()
    for partner_outside_centers in (0, 1):
        center_count = 2 + partner_outside_centers
        double_count = 9 - partner_outside_centers
        for centers in combinations_with_replacement(labels, center_count):
            partner_choices = labels if partner_outside_centers else (-1,)
            for partner in partner_choices:
                slots = [5 - centers.count(i) - (partner == i) for i in labels]
                for counts in allocations(double_count, len(SMALL_PAIRS)):
                    degree = [sum(count for pair, count in zip(SMALL_PAIRS, counts) if i in pair)
                              for i in labels]
                    if degree != slots:
                        continue
                    equivalents = []
                    for relabel in relabelings:
                        new_counts = [0] * len(SMALL_PAIRS)
                        for pair, count in zip(SMALL_PAIRS, counts):
                            image = tuple(sorted(relabel[i] for i in pair))
                            new_counts[SMALL_PAIRS.index(image)] = count
                        new_centers = tuple(sorted(relabel[i] for i in centers))
                        new_partner = -1 if partner == -1 else relabel[partner]
                        equivalents.append((partner_outside_centers, new_centers, new_partner,
                                            tuple(new_counts)))
                    seen.add(min(equivalents))
    assert len(seen) == 47
    return tuple(sorted(seen))


def small_sites(profile):
    partner_outside_centers, center_colors, partner_color, counts = profile
    centers = set(range(len(center_colors)))
    if not partner_outside_centers:
        centers.add(Y)
    sites = [set() for _ in range(4)]
    for center, name in enumerate(center_colors):
        sites[name].add(center)
    if partner_outside_centers:
        sites[partner_color].add(Y)
    points = iter(sorted(OFF_X - centers - {Y}))
    for pair, count in zip(SMALL_PAIRS, counts):
        for _ in range(count):
            point = next(points)
            for name in pair:
                sites[name].add(point)
    result = tuple(map(frozenset, sites))
    assert all(len(site) == 5 for site in result)
    return sorted(centers), result


def formula(profile, extra, both):
    centers, special = small_sites(profile)
    if len(set(special)) != 4:
        return None
    center_names = dict(zip(centers, range(4, 7)))
    pool = IDPool()
    rows = {row: pool.id(("row", row)) for row in OTHER_ROWS
            if not any(row <= site for site in special)}
    exceptional = {pair: pool.id(("exception", pair)) for pair in OTHER_PAIRS}
    uses = []
    for site in SITES:
        if site in special:
            names = [special.index(site)]
        elif X not in site:
            names = [7] + [center_names[point] for point in centers if point in site]
        else:
            names = [i for i in range(8 + extra) if i >= 4 or site & special[i]]
        uses.append({name: pool.id((site, name)) for name in names})

    clauses = []
    for i, (site, menu) in enumerate(zip(SITES, uses)):
        omissions = [rows[row] for row in map(frozenset, combinations(sorted(site), 4))
                     if row in rows]
        clauses.append(list(menu.values()) + omissions)
        clauses.extend([-first, -second] for first, second in combinations(menu.values(), 2))
        for j, other in enumerate(SITES[:i]):
            if not site & other:
                clauses.extend([-menu[name], -uses[j][name]]
                               for name in menu.keys() & uses[j].keys())
    for name in range(8 + extra):
        clauses.append([menu[name] for site, menu in zip(SITES, uses)
                        if (name >= 8 or X not in site) and name in menu])
        if both:
            clauses.append([menu[name] for site, menu in zip(SITES, uses)
                            if Y not in site and name in menu])

    for pair in map(frozenset, combinations(range(13), 2)):
        palette = {name: pool.id(("pair", pair, name)) for name in range(8 + extra)}
        for site, menu in zip(SITES, uses):
            if not site & pair:
                clauses.extend([-literal, palette[name]] for name, literal in menu.items())
        capacity = 6 + (pair == PARTNER)
        bits = list(palette.values())
        if pair in exceptional:
            bits.append(-exceptional[pair])
            capacity += 1
        clauses.extend(CardEnc.atmost(bits, bound=capacity, vpool=pool).clauses)

    for point in sorted(GROUND - PARTNER):
        incident = [literal for row, literal in rows.items() if point in row]
        incident += [literal for pair, literal in exceptional.items() if point in pair]
        clauses.extend(CardEnc.atmost(incident, bound=1, vpool=pool).clauses)
    clauses.extend(CardEnc.atmost(list(rows.values()), bound=2, vpool=pool).clauses)
    clauses.extend(CardEnc.atmost(list(rows.values()) + list(exceptional.values()),
                                 bound=3, vpool=pool).clauses)
    clauses.extend(CardEnc.atmost(list(exceptional.values()), bound=2, vpool=pool).clauses)
    for first, second in combinations(exceptional.values(), 2):
        clauses.append([-first, -second, *rows.values()])
    return clauses


def verify(profile, extra, both):
    clauses = formula(profile, extra, both)
    if clauses is None:
        return 0, 0
    with Solver(name="glucose4", bootstrap_with=clauses, with_proof=True) as solver:
        if solver.solve():
            raise ValueError(("satisfiable", profile, extra, both))
        with Solver(name="m22", bootstrap_with=clauses) as replay:
            count = 0
            for line in solver.get_proof():
                if line.startswith("d"):
                    continue
                row = list(map(int, line.split()))
                assert row and row.pop() == 0
                assert not replay.propagate(assumptions=[-literal for literal in row])[0]
                count += 1
                if not row or not replay.add_clause(row, no_return=False):
                    return len(clauses), count
    raise ValueError("incomplete proof")


if __name__ == "__main__":
    from sys import argv

    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify_degrees()
    cases = profiles()
    for extra in [int(argv[1])] if argv[1:] else range(3):
        total = 0
        for index, profile in enumerate(cases):
            clauses, additions = verify(profile, extra, extra == 0)
            print(extra, index, clauses, additions, flush=True)
            total += additions
        print("Total", extra, total, flush=True)

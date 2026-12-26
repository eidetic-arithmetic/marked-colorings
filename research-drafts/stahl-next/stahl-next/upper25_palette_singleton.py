"""Palette tests for one singleton projection and three ordinary quadruples."""

from itertools import combinations

from pysat.card import CardEnc
from pysat.formula import IDPool
from pysat.solvers import Solver

from upper25_palette_growth import candidates
from upper25_palette_thirteen import GROUND, SITES, X, Y, profiles, small_sites


ORDINARY_ROWS = tuple(map(frozenset, combinations(sorted(GROUND - {Y}), 4)))
PAIRS = tuple(map(frozenset, combinations(sorted(GROUND), 2)))
DISJOINT = tuple(tuple(j for j, other in enumerate(SITES[:i]) if not site & other)
                 for i, site in enumerate(SITES))


def verify_counts():
    assert set(candidates(12, 2, 1)) == {
        (2, 0, 4, (4, 5, 5, 5)),
        (2, 0, 4, (5, 5, 5, 5)),
        (2, 1, 3, (5, 5, 5, 5)),
    }
    remaining = {(degree, empty, singles, cores)
                 for degree, empty, singles, cores in candidates(13, 3, 4)
                 if singles + sum(cores) >= 12 * degree}
    assert remaining == {
        (2, 0, 5, (4, 5, 5, 5)),
        (2, 0, 5, (5, 5, 5, 5)),
        (2, 1, 4, (5, 5, 5, 5)),
        (2, 0, 2, (3, 3, 3, 3, 3, 3, 4)),
    }


def formula(profile, extra, require_partner):
    centers, special = small_sites(profile)
    if len(set(special)) != 4:
        return None
    center_names = dict(zip(centers, range(4, 7)))
    pool = IDPool()
    rows = {row: pool.id(("row", row)) for row in ORDINARY_ROWS
            if not any(row <= site for site in special)}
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
        for j in DISJOINT[i]:
            clauses.extend([-menu[name], -uses[j][name]] for name in menu.keys() & uses[j].keys())
    for name in range(8 + extra):
        clauses.append([menu[name] for site, menu in zip(SITES, uses)
                        if (name >= 8 or X not in site) and name in menu])
    for pair in PAIRS:
        palette = [pool.id(("pair", pair, name)) for name in range(8 + extra)]
        for site, menu in zip(SITES, uses):
            if not site & pair:
                clauses.extend([-literal, palette[name]] for name, literal in menu.items())
        clauses.extend(CardEnc.atmost(palette, 6 + (Y in pair), vpool=pool).clauses)
    for point in sorted(GROUND - {Y}):
        incident = [literal for row, literal in rows.items() if point in row]
        clauses.extend(CardEnc.equals(incident, 1, vpool=pool).clauses)

    if require_partner:
        partners = {point: pool.id(("partner", point)) for point in sorted(GROUND - {X, Y})}
        clauses.append(list(partners.values()))
        for point, chosen in partners.items():
            clauses.append([-chosen] + [literal for row, literal in rows.items() if {X, point} <= row])
            for name in range(8):
                clauses.append([-chosen] + [menu[name] for site, menu in zip(SITES, uses)
                                            if point not in site and name in menu])
    return clauses


def verify(profile, extra, require_partner):
    clauses = formula(profile, extra, require_partner)
    if clauses is None:
        return 0, 0
    with Solver(name="glucose4", bootstrap_with=clauses, with_proof=True) as solver:
        if solver.solve():
            raise ValueError(("satisfiable", profile, extra, require_partner))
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
    verify_counts()
    patterns = profiles()
    for extra in [int(argv[1])] if argv[1:] else range(2):
        total = 0
        for index, profile in enumerate(patterns):
            clauses, additions = verify(profile, extra, extra == 0)
            print(extra, index, clauses, additions, flush=True)
            total += additions
        print("Total", extra, total, flush=True)

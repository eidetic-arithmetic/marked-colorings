"""Two-weight price on the stable five-sets of short cycles."""

from itertools import combinations

from pysat.card import CardEnc
from pysat.solvers import Solver


def stable_sites(vertices):
    edges = [(1 << a) | (1 << b) for a, b in zip(vertices, vertices[1:] + vertices[:1])]
    for points in combinations(vertices, 5):
        site = sum(1 << point for point in points)
        if all(site & edge != edge for edge in edges):
            yield site


def first_use(site_count, names, fixed):
    """Order the unfixed names by their first occurrence."""
    previous = []
    fresh = names * site_count + 1
    for site in range(1, site_count):
        seen = []
        for offset, name in enumerate(range(fixed + 1, names + 1)):
            used = site * names + name
            current = fresh
            fresh += 1
            yield [-used, current]
            if previous:
                yield [-previous[offset], current]
                yield [-current, used, previous[offset]]
            else:
                yield [-current, used]
            if offset:
                guard = [previous[offset - 1]] if previous else []
                yield [-used, site * names + name - 1, *guard]
            seen.append(current)
        previous = seen


def clauses(order, names, positions):
    marks = tuple(1 << position for position in positions)
    ground = list(range(order))
    basic = (order, names) == (13, 5)
    sites = [(site, 1 + sum(bool(site & mark) for mark in marks))
             for site in stable_sites(ground)]
    sites.sort(key=lambda item: -item[1])

    for i, (site, demand) in enumerate(sites):
        palette = range(i * names + 1, (i + 1) * names + 1)
        for subset in combinations(palette, names + 1 - demand):
            yield list(subset)
        if not basic:
            for subset in combinations(palette, demand + 1):
                yield [-k for k in subset]
        for j in range(i):
            if not site & sites[j][0]:
                for k in range(1, names + 1):
                    yield [-i * names - k, -j * names - k]
    # Rename a demanded set of colors at the first site.
    for name in range(1, sites[0][1] + 1):
        yield [name]

    if not basic:
        index = {site: i for i, (site, demand) in enumerate(sites)}
        for omitted in ground:
            remaining = [mark for mark in marks if mark != 1 << omitted]
            if len(remaining) < (3 if order == 13 else 2):
                continue
            shortcut = [point for point in ground if point != omitted]
            rows = [(site, index[site]) for site in stable_sites(shortcut)]
            for name in range(1, names + 1):
                yield [i * names + name for site, i in rows]
            if order == 15 and len(remaining) >= 3:
                for mark in sorted(set(remaining)):
                    for name in range(1, names + 1):
                        yield [i * names + name for site, i in rows if not site & mark]

        if order == 13:
            # A star centered at a mark could be paid, leaving two units.
            for mark in sorted(set(marks)):
                for name in range(1, names + 1):
                    yield [i * names + name for i, (site, demand) in enumerate(sites)
                           if not site & mark]
        else:
            # Otherwise deleting a name from the full cycle would still cover it.
            ordinary = [i for i, (site, demand) in enumerate(sites) if demand == 1]
            for name in range(1, names + 1):
                yield [i * names + name for i in ordinary]
        yield from first_use(len(sites), names, sites[0][1])


def rup(original, label):
    with Solver(name="glucose4", bootstrap_with=original, with_proof=True) as solver:
        if solver.solve():
            raise ValueError(("satisfiable", label))
        with Solver(name="m22", bootstrap_with=original) as verifier:
            retained = 0
            for line in solver.get_proof():
                if line.startswith("d"):
                    continue
                clause = list(map(int, line.split()))
                assert clause and clause.pop() == 0
                assert not verifier.propagate(assumptions=[-x for x in clause])[0]
                retained += 1
                if not clause or not verifier.add_clause(clause, no_return=False):
                    return len(original), retained
    raise ValueError("incomplete proof")


def independence_twelve():
    sites = list(stable_sites(list(range(12))))
    original = CardEnc.atleast(list(range(1, len(sites) + 1)), bound=16).clauses
    original.extend([-i, -j] for i, site in enumerate(sites, 1)
                    for j, other in enumerate(sites[:i - 1], 1) if not site & other)
    return rup(original, "independence on the twelve-cycle")


def configurations(order, units):
    if units == 2:
        for separation in range(order // 2 + 1):
            yield (0, separation)
        return
    for separation in range(1, order // 2 + 1):
        yield (0, 0, separation)
    # Three distinct points are determined by the three distances between them.
    for first in range(1, order // 3 + 1):
        for second in range(first, (order - first) // 2 + 1):
            yield (0, first, first + second)


if __name__ == "__main__":
    from sys import argv

    if not __debug__:
        raise RuntimeError("Enable assertions")
    order = int(argv[1]) if argv[1:] else 13
    units = int(argv[2]) if len(argv) > 2 else (3 if order == 15 else 2)
    palette_sizes = {(13, 2): 5, (14, 2): 6, (13, 3): 6, (15, 3): 7}
    if (order, units) not in palette_sizes:
        raise SystemExit("Usage: upper25_stable_budget.py [order [units]]")
    if (order, units) == (13, 3):
        print("independence at twelve", *independence_twelve(), flush=True)
    total = 0
    for positions in configurations(order, units):
        original = list(clauses(order, palette_sizes[order, units], positions))
        count, additions = rup(original, (order, positions))
        total += additions
        print(order, positions, count, additions, flush=True)
    print("checked additions", total, flush=True)

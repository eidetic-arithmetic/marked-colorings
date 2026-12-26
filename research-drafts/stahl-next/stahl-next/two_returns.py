"""Check two simultaneous changes of reference. See Two-Returns.md."""
import argparse
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path

from layer_return import layers
from matching48 import A, B, C, M, orbit, survives


def mask(s):
    return sum(1 << i for i in s)


def move(s, g):
    return frozenset(g[i] for i in s)


def image(x, g):
    return tuple(sorted(tuple(sorted((g[i], g[j]))) for i, j in x))


group = [p + tuple(i + 5 for i in p) + q
         for p in permutations(range(5)) for q in ((10, 11), (11, 10))]
aa, bb, cc = [sorted({image(x, g) for g in group}) for x in (A, B, C)]
tests = aa + bb + cc
sites = sorted(map(frozenset, combinations(range(12), 5)), key=mask)
on = {s for s in sites if survives(s, M)}
outside = [s for s in sites if s not in on]
ref = [frozenset(i if i in u else i+5 for i in range(5))
       for u in combinations(range(5), 2)]
retained = {x: {s for s in sites if survives(s, x)} for x in tests}
incidence = [[i for i, x in enumerate(tests) if s in retained[x]] for s in outside]


@lru_cache(None)
def precompute(x):
    # At most one of the required layer members retained by M can be outside ref.
    return [(l, u, v, l & on) for l, u, v in layers(x) if len((l & on) - set(ref)) <= 1]


def options(x, known, eliminated):
    # Layer at x, allowing at most one extra, even a repetition.
    here = [s for s in known if s in retained[x]]
    for layer, first, spare, overlap in precompute(x):
        if not overlap <= set(here) or len(here) - len(overlap) > 1:
            continue
        rest = here.copy()
        for s in overlap:
            rest.remove(s)
        if rest:
            t, = rest
            if (len(t & first), len(t & spare)) in eliminated:
                continue
        yield (x, frozenset(layer - on), len(rest))


def ten():
    for x in (A, B):
        assert not list(options(x, ref, set()))
    (case,) = options(C, ref, set())
    assert len(case[1]) == 9 and all(orbit(s) == (1, 2, 0) for s in case[1])
    for s in outside:
        a, b, c = [sum(s in retained[x] for x in family) for family in (aa, bb, cc)]
        # Nine times the prices 40, 35, 30. Clear the other denominators by 120.
        fee = 360*a + 2*315*b + 6*(270 + 60*(orbit(s) == (1, 2, 0)))*c
        assert fee <= 120*9*23
        assert 6*a + 2*3*b + 6*2*c == 120*12//5
    assert 40*10 + 35*8 + 30*11 > 23*43
    print("Minimum ten: charge at most 23, requirement 1010")


def find_weights(needs):
    # Optional discovery only. Rounding is followed by the exact test below.
    import numpy as np
    from scipy.optimize import linprog
    a = np.zeros((len(outside), len(tests)))
    for j, cols in enumerate(incidence):
        a[j, cols] = 1
    result = linprog(-np.array(needs, dtype=float), a, np.ones(len(outside)))
    assert result.success
    return [round(100000*x) for x in result.x]


def test_weights(known, bounds, data, generate):
    needs = [b - sum(s in retained[x] for s in known) for b, x in zip(bounds, tests)]
    if generate:
        costs = find_weights(needs)
        print(*costs, file=data, flush=True)
    else:
        costs = list(map(int, next(data).split()))
    assert len(costs) == len(tests) and min(costs) >= 0
    cap = max(sum(costs[i] for i in cols) for cols in incidence)
    charge = sum(a*b for a, b in zip(costs, needs))
    assert charge > (53 - len(known))*cap
    return charge - (53 - len(known))*cap


def paired(known, e, bounds, data, generate):
    assert bounds == [12]*180 + [11]*20
    a, b, c = [sum(e in retained[x] for x in fam) for fam in (aa, bb, cc)]
    assert 6*a + 2*3*b + 6*2*c == 120*5
    # Need two distinct C translates with eleven retained occurrences.
    choices = [r for x in cc for r in options(x, known, set())]
    choices.sort(key=lambda r: (r[0], sorted(map(mask, r[1])), r[2]))
    # All compatible layers, ignoring the orientation once their sites are known.
    choices = list(dict.fromkeys(choices))
    idx = {item: i for i, item in enumerate(choices)}
    maps = [[idx[image(x, g), frozenset(move(s, g) for s in loss), r]
             for x, loss, r in choices] for g in group if move(e, g) == e]
    seen = set()
    failed = 0
    margins = []
    for i, j in combinations(range(len(choices)), 2):
        x, y = choices[i], choices[j]
        if x[0] == y[0] or (i, j) in seen:
            continue
        seen.update(tuple(sorted((p[i], p[j]))) for p in maps)
        if any(u[2] + len((v[1] - u[1]) & retained[u[0]]) > 1
               for u, v in ((x, y), (y, x))):
            failed += 1
            continue
        # Use each forced outside site once, even in the intersection.
        larger = known + list(x[1] | y[1])
        margins.append(test_weights(larger, bounds, data, generate))
    return len(choices), failed, len(margins), min(margins)


def run(data, generate):
    assert len(group) == 240 and [len(x) for x in (aa, bb, cc)] == [120, 60, 20]
    assert len(retained) == 200 and len(on) == 192 and len(outside) == 600
    assert [len(retained[x] & set(ref)) for x in (A, B, C)] == [2, 4, 1]
    ten()
    direct = [(2, 0), (2, 1), (3, 0), (1, 1), (3, 1)]
    two = [(0, 1), (0, 0), (5, 0), (1, 0), (4, 0), (4, 1)]
    eliminated = set()
    for typ in direct + two:
        possible = {s for s in on if orbit(s)[1:] == typ}
        e = min(possible, key=mask)
        assert {move(e, g) for g in group} == possible
        known = ref + [e]
        bounds = [11 if any(options(x, known, eliminated)) else 12 for x in aa + bb]
        bounds += [11]*20
        if typ in direct:
            print(typ, "direct", test_weights(known, bounds, data, generate))
        else:
            print(typ, "pairs", paired(known, e, bounds, data, generate))
        eliminated.add(typ)
    assert eliminated == {orbit(s)[1:] for s in on}
    if not generate:
        assert next(data, None) is None


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", type=Path, help="create new prices with SciPy")
    args = parser.parse_args()
    path = args.generate or Path(__file__).with_name("two_returns.txt")
    with path.open("x" if args.generate else "r") as f:
        run(f, args.generate is not None)

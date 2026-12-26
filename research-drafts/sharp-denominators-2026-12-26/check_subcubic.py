"""Finite checks of (S), (T) and (W) of the maximum degree three construction."""
from fractions import Fraction as F
from itertools import product


# For each pair, give the parents of its left and right outputs.
cycle = ['F5', 'E1', 'E2', 'E3', 'H', 'F6']
parents = {
    'U': ('B1L', 'B2L'), 'W': ('UR', 'F4R'), 'H': ('F3L', 'F4L'),
    'E1': ('UL', 'WR'), 'E2': ('WL', 'F1L'), 'E3': ('B3L', 'F2L')}
for i in range(1, 4):
    parents[f'A{i}'] = (f'A{i}L', f'B{i}R')
    parents[f'B{i}'] = (f'A{i}R', f'F{i}R')
for j in range(6):
    parents[f'F{j+1}'] = (cycle[j]+'R', cycle[(j+1) % 6]+'L')
previous = {g+s: v for g, pair in parents.items() for s, v in zip('LR', pair)}
child = {v: r for r, v in previous.items()}
assert len(child) == 36 and child.keys() == previous.keys()


def sibling(r):
    return r[:-1] + ('L' if r[-1] == 'R' else 'R')


partner = {r: previous[sibling(child[r])] for r in previous}
assert all(partner[partner[r]] == r != partner[r] for r in previous)


def rule(g, a, b):
    if g[0] == 'A':
        return 1-a, a
    if g[0] in 'BW':
        return 1-a, 0
    if g == 'U':
        return 1-a, a*(1-b)
    return 0, 1


def check_pairs():
    inputs = {'A': (None, 0), 'B': (None, 1), 'E': (None, 0),
              'U': (None, None), 'W': (None, 1), 'H': (0, 0), 'F': (1, 0)}
    possible = {r: set() for r in previous}
    mass = {r: F(0) for r in previous}
    for g in parents:
        trials = [(a, b) for a, b in product([0, 1], repeat=2)
                  if all(x in (None, y) for x, y in zip(inputs[g[0]], (a, b)))]
        if g == 'W':
            trials = [(0, 1)]*3 + [(1, 1)]
        for a, b in trials:
            p, q = rule(g, a, b)
            assert p+q == 1-a*b and p*a == q*b == 0
            for side, bit in zip('LR', (p, q)):
                possible[g+side].add((bit, not (a or b)))
                mass[g+side] += F(bit, len(trials))
    assert sum(mass.values()) == 16
    assert sum(mass[a]*mass[b] for a, b in parents.values()) == 2
    for g, (a, b) in parents.items():
        for v, x in zip((a, b), inputs[g[0]]):
            assert x is None or all(z == x for z, _ in possible[v])
        for (p, free1), (q, free2) in product(possible[a], possible[b]):
            if p*q:
                assert not free1 and not free2 and g[0] in 'BUW'
    # A forced partner which always uses the color resolves the entire pair.
    fixed = {r for r in previous if not any(f for _, f in possible[r])}
    while len(fixed) < 36:
        added = set()
        for r, v in partner.items():
            if v in fixed and all(z for z, _ in possible[v]):
                assert all(not p for p, free in possible[r] if free)
                added.update([r, sibling(r)])
        assert added - fixed
        fixed.update(added)
    print('All 36 roles pass the sibling, collision, baseline and forcing tests.')


def trace(r, side, i, t, m):
    # Use the exponent in the cyclic enumeration as the point index.
    for k in range(t):
        if k == 2:
            assert r in ('A1R', 'A2R')
            r, side = sibling(r), 1-side
        r, i = previous[r], (i-side) % m
    return r, side, i


def check_routing(m):
    for e in [0, 1]:
        seen = set()
        for t in range(3, m+4):
            for i in range(m):
                a, e1, u = trace('UL', 1-e, i, t, m)
                b, e2, v = trace('UR', e, i, t, m)
                assert (a, b, e1, e2) == ('A1L', 'A2L', e, 1-e)
                assert (v-u-(2*e-1)*(t-4)) % m == 0
                if t < m+3:
                    assert (u, v) not in seen
                    seen.add((u, v))
                else:
                    assert (u, v) in seen
        assert len(seen) == m*m
    print('Both routes cover every ordered pair and repeat a diagonal for m =', m)


if __name__ == '__main__':
    check_pairs()
    for m in (7, 15, 31):
        check_routing(m)

"""Exact replay of upper27.txt. See Upper-Layers.md. Requires NumPy, no optimizer."""

from collections import defaultdict
from dataclasses import astuple
from pathlib import Path

import cross_four
import cross_mixed
from five import forest
from thirtytwo import forest_check
from upper_prices import Box, Profile, SCALE, margin


def decode(line):
    fields = line.split()
    p = Profile(*map(int, fields[:3]))
    box = Box(*map(int, fields[3:9]))
    bonus = int(fields[9])
    assert p.z in (6, 7, 8) and p.second in (0, 1) and 0 <= p.trace <= 5
    assert 0 <= box.lo <= box.hi <= 5*p.b
    assert 0 <= box.x <= box.y <= 10*p.b and 0 <= box.d <= box.f <= 2*p.m
    prices = {'one': SCALE}
    for item in fields[10:]:
        k, v = item.split('=')
        assert k not in prices
        prices[k] = int(v)
    return p, box, bonus, prices


def bits(start, end):
    return (1 << (end+1))-(1 << start)


def coverage(rows):
    """Cover every possible (E, X, B). Each mask is indexed by B."""
    masks = defaultdict(int)
    for p, a, _, _ in rows:
        covered = bits(a.d, a.f)
        for e in range(a.lo, a.hi+1):
            for x in range(a.x, min(2*e, a.y)+1):
                masks[p, e, x] |= covered
    for z in (6, 7, 8):
        for side in (0, 1):
            any_trace = Profile(z, side, 5)
            m = any_trace.m
            for e in range(5*any_trace.b+1):
                for x in range(2*e+1):
                    # B >= 2m-2E+X and 2B <= 4m-2E+X, by summing over vertices.
                    lo, hi = max(0, 2*m-2*e+x), min(2*m, (4*m-2*e+x)//2)
                    if lo > hi:
                        continue
                    want = bits(lo, hi) & ~masks.get((any_trace, e, x), 0)
                    if want:
                        for tr in range(5):
                            p = Profile(z, side, tr)
                            absent = want & ~masks.get((p, e, x), 0)
                            assert not absent, (p, e, x, (absent & -absent).bit_length()-1)


def check(row):
    p, box, bonus, prices = row
    value = margin(*row)
    where = astuple(p)+astuple(box)+(bonus,)
    assert value > 0, (where, value)
    return value, where


def verify():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cross_four.verify()
    cross_mixed.verify()
    forest_check(forest)
    rows = [decode(line) for line in Path(__file__).with_name('upper27.txt').read_text().splitlines()]
    coverage(rows)
    print('27 verified rows', len(rows), 'minimum margin in units of 1/(10*S)', min(map(check, rows)))
    return {(27, z, z) for z in (6, 7, 8)}


if __name__ == '__main__':
    print(sorted(verify()))

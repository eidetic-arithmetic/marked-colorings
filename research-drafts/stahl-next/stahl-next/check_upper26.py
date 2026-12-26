"""Exact replay of upper26.txt using Python and NumPy."""

from collections import defaultdict
from dataclasses import astuple
from pathlib import Path

import cross_four
import cross_mixed
import upper_wedges
from five import forest
from thirtytwo import forest_check
from upper26_prices import Box, Profile, margin


MODES = {(6, 0): 4, (7, 0): 2, (8, 0): 2, (9, 0): 1, (10, 0): 1,
         (6, 1): 1, (7, 1): 1, (8, 1): 1}


def decode(line):
    fields = line.split()
    p = Profile(*map(int, fields[:4]))
    a = Box(*map(int, fields[4:12]))
    bonus = int(fields[12])
    assert 0 <= p.mode < MODES[p.z, p.d] and 0 <= p.trace <= 5
    assert 0 <= a.lo <= a.hi <= 5*p.b
    assert 0 <= a.x <= a.y <= 10*p.b and 0 <= a.d <= a.f <= 2*p.m
    assert 0 <= a.tmin <= a.tmax <= 10*p.b
    prices = {'one': 10**6}
    for field in fields[13:]:
        k, v = field.split('=')
        assert k not in prices
        prices[k] = int(v)
    return p, a, bonus, prices


def rectangle(width, lo, hi, start, end):
    """Bit mask for lo <= B <= hi and start <= T <= end."""
    row = (1 << (end+1))-(1 << start)
    rep = ((1 << (width*(hi-lo+1)))-1)//((1 << width)-1)
    return (row*rep) << (width*lo)


def coverage(rows):
    by_edge = defaultdict(list)
    for p, a, _, _ in rows:
        covered = rectangle(10*p.b+1, a.d, a.f, a.tmin, a.tmax)
        for e in range(a.lo, a.hi+1):
            by_edge[p.z, p.d, p.mode, e].append((p.trace, a.x, a.y, covered))
    for (z, d), modes in MODES.items():
        p = Profile(z, d, 0, 0)
        for mode in range(modes):
            for e in range(5*p.b+1):
                masks = [[0]*(2*e+1) for _ in range(6)]
                for tr, left, right, covered in by_edge[z, d, mode, e]:
                    for x in range(left, min(right, 2*e)+1):
                        masks[tr][x] |= covered
                for x in range(2*e+1):
                    lo, hi = max(0, 2*p.m-2*e+x), min(2*p.m, (4*p.m-2*e+x)//2)
                    if lo > hi:
                        continue
                    want = rectangle(10*p.b+1, lo, hi, 0, 2*e) & ~masks[5][x]
                    if want:
                        for tr in range(5):
                            missing = want & ~masks[tr][x]
                            if missing:
                                i = (missing & -missing).bit_length()-1
                                raise AssertionError((z, d, mode, tr, e, x, *divmod(i, 10*p.b+1)))


def check(row):
    p, box, bonus, prices = row
    value = margin(*row)
    where = astuple(p)+astuple(box)+(bonus,)
    assert value > 0, (where, value)
    return value, where


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    cross_four.verify()
    cross_mixed.verify()
    upper_wedges.verify()
    forest_check(forest)
    path = Path(__file__).with_name('upper26.txt')
    rows = [decode(s) for s in path.read_text().splitlines()]
    coverage(rows)
    print('26 verified rows', len(rows), 'minimum margin in units of 1/(10*S)', min(map(check, rows)))
    return {(26, z+d, z) for z, d in MODES}


if __name__ == '__main__':
    print(sorted(verify()))

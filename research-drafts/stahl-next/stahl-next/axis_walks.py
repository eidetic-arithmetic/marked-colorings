"""Verify the integer certificates of Three-Axes.md without an LP library."""
from collections import Counter
from itertools import combinations_with_replacement, product
from pathlib import Path

PALETTE = (1, 3, 2, 6, 4, 5, 0, 7)
SITES = [s for s in range(4096) if s.bit_count() == 5]
BASE = tuple(3 << i for i in range(0, 12, 2))


def permitted(labels):
    """Intersections of endpoint palettes on the retained sites."""
    masks = dict.fromkeys(SITES, 7)
    for x, j in product(range(64), range(6)):
        if x >> j & 1:
            continue
        s = sum(1 << (2*i + (x >> i & 1)) for i in range(6) if i != j)
        masks[s] = PALETTE[labels[x]] & PALETTE[labels[x ^ (1 << j)]]
    return masks


def conflict(v, w):
    s, i = v
    t, j = w
    return (s == t and i != j) or (i == j and not (s & t))


def verify(head, lines, target=90, fixed=()):
    name, scale, expected = head
    scale, expected = int(scale), int(expected)
    r = len(name).bit_length() - 1
    assert len(name) == 1 << r and r <= 6 and scale > 0
    labels = list(map(int, name)) * (64 >> r)
    assert all(PALETTE[labels[x]] ^ PALETTE[labels[63-x]] == 7 for x in range(64))
    allowed = permitted(labels)
    costs = {}
    allowed_type = {}
    kind = {}
    for s, mask in allowed.items():
        key = (s & ((1 << (2*r))-1), tuple(sorted((s & p).bit_count() for p in BASE[r:])))
        kind[s] = key
        assert allowed_type.setdefault(key, mask | 8) == mask | 8
        costs.setdefault(key, [0]*4)[3] += scale

    for site, color, present in fixed:
        assert site in kind and 0 <= color < 3
        key = kind[site]
        assert costs[key][3] == scale  # The type is a single site.
        allowed_type[key] &= (1 << color) if present else ~(1 << color)
        assert allowed_type[key] != 0

    def charge_matching(matching, amount):
        for s in SITES:
            if all(s & p != p for p in matching):
                costs[kind[s]][3] += amount

    penalty = mass = 0
    lengths = Counter()
    for row in lines:
        mode, amount, *words = row.split()
        amount = int(amount)
        assert amount > 0
        if mode == 'M':
            assert len(words) == 6 and all(len(p) == 2 for p in words)
            assert sorted(''.join(words)) == list('0123456789AB')
            charge_matching([sum(1 << int(i, 16) for i in p) for p in words], -amount)
            mass += amount
        else:
            assert mode == 'W' and len(words) >= 2
            walk = [(int(w[:3], 16), int(w[3:])) for w in words]
            for (s, i), other in zip(walk, walk[1:] + walk[:1]):
                assert s in kind and 0 <= i < 3 and conflict((s, i), other)
                costs[kind[s]][i] += amount
            penalty += amount * (len(walk)//2)
            lengths[len(walk)] += 1
    charge_matching(BASE, mass)
    total = sum(min(x for i, x in enumerate(row) if (allowed_type[key] >> i) & 1)
                for key, row in costs.items()) - penalty
    assert total == expected and total > (target-1)*scale
    print(name, total, scale, 'matchings', len(lines)-sum(lengths.values()),
          'walks', sorted(lengths.items()))
    return name


def check_file(filename, target=90):
    assert __debug__, 'Assertions must be enabled'
    entries = Path(__file__).with_name(filename).read_text().strip().split('\nC ')
    assert entries[0].startswith('C ')
    entries[0] = entries[0][2:]
    keys = set()
    for entry in entries:
        head, *rows = entry.splitlines()
        code = verify(head.split(), rows, target)
        assert code not in keys
        keys.add(code)
    return keys


def three_axes():
    odd = (1, 2, 4, 7)
    def canonical(t):
        return min(tuple(sorted((a+b*i) % 6 for i in t))
                   for a, b in product(range(6), (1, -1)))
    codes = set()
    for t in sorted({canonical(u) for u in combinations_with_replacement(range(6), 4)}):
        labels = [0]*8
        for i, a in zip(odd, t):
            labels[i] = a
            labels[7-i] = (a+3) % 6
        if list(permitted(labels * 8).values()).count(0) <= 21:
            codes.add(''.join(map(str, labels)))
    assert codes == {'10052334', '10152434', '10103434'}
    return codes - {'10103434'}  # Covered by Two-Axes.md.


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    assert check_file('three_axes.txt', target=91) == three_axes()

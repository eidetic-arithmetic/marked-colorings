"""Check all 45 four-coordinate classes, including the split at site 02F."""
from pathlib import Path

from axis_walks import PALETTE, check_file, verify
from four_axes import patterns


def conditioned():
    word = '0015152415242433'
    # Swap the two ends of pair zero and interchange colors 1 and 2.
    site = 0x02F
    assert site & 3 == 3
    for x, c in enumerate(word):
        p = PALETTE[int(c)]
        swapped = (p & 1) | ((p & 2) << 1) | ((p & 4) >> 1)
        assert swapped == PALETTE[int(word[x ^ 1])]

    cases = [
        [(site, 1, True)],  # By the symmetry this also treats color 2.
        [(site, 1, False), (site, 2, False)],
    ]
    entries = Path(__file__).with_name('four_split.txt').read_text().strip().split('\nC ')
    assert entries[0].startswith('C ') and len(entries) == len(cases)
    entries[0] = entries[0][2:]
    for entry, fixed in zip(entries, cases):
        head, *rows = entry.splitlines()
        assert verify(head.split(), rows, fixed=fixed) == word
    return {word}


def construction():
    """Count retained misses of the three strict majorities for every matching."""
    def match(left):
        if not left:
            yield ()
            return
        x = left & -left
        rest = left ^ x
        while rest:
            y = rest & -rest
            rest ^= y
            for tail in match(left ^ x ^ y):
                yield (x | y,) + tail

    blocks = (0b11111, 0b111 << 5, 0b111 << 8)
    misses = [s for s in range(4096) if s.bit_count() == 5
              and all(2*(s & b).bit_count() < b.bit_count() for b in blocks)]

    def count(m):
        return sum(all((s & p) != p for p in m) for s in misses)

    chosen = ((0, 5), (1, 6), (2, 8), (3, 9), (4, 11), (7, 10))
    assert len(misses) == 90 and count([(1 << i) | (1 << j) for i, j in chosen]) == 16
    counts = [count(m) for m in match(4095)]
    assert len(counts) == 10395 and min(counts) == 16 and counts.count(16) == 1080

    def forced(x):
        points = [1 << pair[(x >> i) & 1] for i, pair in enumerate(chosen)]
        mask = 0
        for p in points:
            s = sum(points) ^ p
            colors = sum(1 << j for j, b in enumerate(blocks)
                         if 2*(s & b).bit_count() > b.bit_count())
            if colors.bit_count() == 1:
                mask |= colors
        return mask

    for i, x in enumerate([5, 5, 9, 5, 5, 5]):
        assert forced(x) & forced(63 ^ x ^ (1 << i))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    construction()
    full = {code for code, (d, _) in patterns() if d == 4}
    pair = check_file('four_axes.txt')
    odd = check_file('four_walks.txt')
    split = conditioned()
    assert (len(pair), len(odd), len(split)) == (40, 4, 1)
    assert full == pair | odd | split and len(full) == 45
    print('All 45 four-coordinate classes checked.')

"""The last crossing. See Opposite-Fives.md."""
import argparse
from collections import Counter
from itertools import combinations_with_replacement, product
import subprocess

from aligned_triple import TOP, bits, subsets


U, K = 2047, 2048
SPECIAL = (1, 4, 1, 4)


def profiles():
    sides = [(u, a) for u in range(1, 6) for a in range(6-u)]
    for p, q in combinations_with_replacement(sides, 2):
        yield p+q


def blocks(pr):
    u, a, w, b = pr
    lo = 0
    result = []
    for size in (u+w-1, a, b, 6-u-a, 6-w-b):
        result.append(((1 << size)-1) << lo)
        lo += size
    assert lo == 11
    return tuple(result)


def layers(pr):
    u, a, w, b = pr
    m, left, right, j, i = blocks(pr)
    for n, l, r, h, g, label in ((u, left, right, j, i, 1),
                                 (w, right, left, i, j, 2)):
        for z, tip in product(subsets(m, n), bits(h)):
            c = z | l | (h ^ tip)
            p = (m ^ z) | g | r
            yield c, p, z, l, r, g, tip, label


class Incompatible(Exception):
    pass


def forced(pr):
    # 0 active, -1 inactive, 1 through 3 the indicated colors.
    out = {}

    def put(z, t):
        assert z.bit_count() == 5
        if out.get(z, t) != t:
            raise Incompatible
        out[z] = t

    for c, p, z, l, r, g, tip, label in layers(pr):
        put(c, 0)
        put(p, label)
        for y in bits(p):
            put(p ^ y ^ tip, 3-label)
            put(p ^ y ^ K, 3)
        for x in bits(c):
            put(c ^ x ^ K, 3)
            put(c ^ x ^ tip, 3-label if x & z else -1 if x & l else 0)
            for y in bits(p):
                if x & z:
                    t = label if y & g else -1 if y & r else 0
                    put(c ^ x ^ y, t)
                    put(p ^ y ^ x, 0 if t == label else -1 if t < 0 else label)
                else:
                    put(c ^ x ^ y, label)
                    put(p ^ y ^ x, -1 if x & l else 3-label)
    return out


def allowed(pr, out):
    roots = list(layers(pr))
    green = [z for z, t in out.items() if t == 3]
    for site in subsets(U, 5):
        if site in out or any(not w & site for w in green):
            continue
        for c, p, z, l, r, g, tip, label in roots:
            overlap = (site & c).bit_count()
            if overlap == 3:
                if site & tip or (z & ~site and site & ~(c | r)):
                    break
            elif overlap != 2:
                break
        else:
            yield site


def local_tables(pr, out, green):
    m, left, right, j, i = blocks(pr)
    x = 1
    z = sum(bits(m)[1:pr[0]])
    h = z | left | j
    p = (m ^ z ^ x) | right | i
    assert h.bit_count() == p.bit_count() == 5
    # Bit zero is a miss, the other bits are ordinary color labels.
    mask = {q: 15 for q in subsets(TOP, 5)}
    for q, t in out.items():
        mask[q] = 1 << max(0, t)
    for q, t in out.items():
        if t > 0:
            for y in subsets(TOP ^ q, 5):
                mask[y] &= ~(1 << t)
    for q in subsets(U, 5):
        if q not in green:
            mask[q] &= 7
    if min(mask.values()) == 0:
        raise Incompatible

    def paired(block, a, b):
        vals = []
        for v in bits(b):
            key = 0
            base = (block ^ a) | v
            for c, d in product(range(4), repeat=2):
                if not (mask[base | x] >> c & 1 and mask[base | K] >> d & 1):
                    continue
                if c*d and c != d and any(
                        out.get(base | y, 0) == 6-c-d and
                        out.get(TOP ^ base ^ x ^ K ^ y, 0) != 0 for y in bits(a)):
                    continue
                key |= 1 << (4*c+d)
            vals.append(key)
        return sorted(vals)

    cells = set()
    rows = []
    for a, b in product(subsets(h, 2), subsets(p, 2)):
        primary = (a | b | x, a | b | K, (h ^ a) | b, a | (p ^ b))
        cells.update(primary)
        for y in bits(a):
            cells.update(((p ^ b) | y | x, (p ^ b) | y | K))
        for v in bits(b):
            cells.update(((h ^ a) | v | x, (h ^ a) | v | K))
        rows.append((a, b, *(mask[q] for q in primary),
                     *paired(h, a, b), *paired(p, b, a)))
    assert len(cells) == 600
    price = sum(mask[q] == 1 for q in mask if q not in cells)
    return price, rows


def check_tables(exe):
    counts = Counter()
    stream = []
    live = []
    for pr in profiles():
        try:
            out = forced(pr)
            if sum(t <= 0 for t in out.values()) >= 90:
                counts['misses'] += 1
                continue
            green = set(allowed(pr, out))
            if len(green) < 11:
                counts['green'] += 1
                continue
            if pr == SPECIAL:
                counts['special'] += 1
                continue
            price, rows = local_tables(pr, out, green)
        except Incompatible:
            counts['incompatible'] += 1
            continue
        stream.append(' '.join(map(str, (*pr, price))))
        stream.extend(' '.join(map(str, row)) for row in rows)
        live.append(pr)
        counts['tables'] += 1
    assert counts['special'] == 1 and sum(counts.values()) == 120
    result = subprocess.run([exe], input='\n'.join(stream)+'\n', text=True,
                            stdout=subprocess.PIPE, check=True)
    lines = [tuple(map(int, s.split())) for s in result.stdout.splitlines()]
    assert [row[:4] for row in lines] == live
    assert all(row[4] > 89*360000 for row in lines)
    print(counts)
    print('minimum numerator', min(lines, key=lambda row: row[4]), flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--tables', default='./opposite_fives')
    parser.add_argument('--last', default='./opposite_last')
    parser.add_argument('--only', choices=['tables', 'last'])
    args = parser.parse_args()
    if args.only != 'last':
        check_tables(args.tables)
    if args.only != 'tables':
        subprocess.run([args.last], check=True)


if __name__ == '__main__':
    main()

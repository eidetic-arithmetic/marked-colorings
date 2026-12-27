"""The varying-triple reduction of Triple-Shapes.md."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from terminal_accounting import bits, kk, options, sub


def large_supports():
    for i in range(1, 5):
        for j in range(1, min(5-i, i)+1):
            r = 5-i-j
            bounds = []
            for (f, d, u), (g, e, v) in product(options(3, i), options(3, j)):
                count = {(3, 2, 0): u*e, (2, 3, 0): v*d, (2, 2, 1): r*d*e}
                count[i, j, r] = max(f*g, count.get((i, j, r), 0))
                bounds.append(sum(count.values()))
            bound = min(bounds)
            print('two', i, j, bound)
            assert bound >= 90
    for n, L in ((7, 1), (7, 2), (8, 1)):
        r = 9 - L - n
        survivors = [f for f, d, g in options(3, n-3)
                     if L*f + 3*(g + r*d) <= 89]
        print(n, L, 'size range',
              (min(survivors), max(survivors)) if survivors else 'empty')


@lru_cache(None)
def tied_orders(degrees):
    blocks = []
    for degree in sorted(set(degrees)):
        positions = [i for i, d in enumerate(degrees) if d == degree]
        blocks.append(list(permutations(positions)))
    return [tuple(j for block in row for j in block)
            for row in product(*blocks)]


def canonical(H):
    n = max(H).bit_length()
    degrees = tuple(sum(t >> i & 1 for t in H) for i in range(n))
    order = sorted(range(n), key=degrees.__getitem__)
    best = None
    for perm in tied_orders(tuple(sorted(degrees))):
        rename = [0]*n
        for i, j in enumerate(perm):
            rename[order[j]] = 1 << i
        word = tuple(sorted(sum(rename[x.bit_length()-1] for x in bits(t))
                            for t in H))
        if best is None or word < best:
            best = word
    return best


def families(n):
    level = {(7,)}
    while level:
        new = set()
        for row in sorted(level):
            size = max(row).bit_length()
            if size == n:
                yield row
            if n == 7 and len(row) == 7:
                continue
            z = (1 << min(size+1, n)) - 1
            for t in sub(z, 3):
                if t not in row and any((t ^ e).bit_count() == 2 for e in row):
                    new.add(canonical((*row, t)))
        level = new


def matching(Q):
    match = {}

    def extend(a, visited):
        for b in Q:
            if a & b or b in visited:
                continue
            visited.add(b)
            if b not in match or extend(match[b], visited):
                match[b] = a
                return True
        return False

    return sum(extend(a, set()) for a in Q)


def test(L, H):
    z = (1 << (9-L)) - 1
    D = {d for e in H for d in sub(e, 2)}
    G = [t for t in sub(z, 3) if t not in H and any(d & t == d for d in D)]
    mass = L*len(H) + 3*len(G)
    if mass > 89:
        return 'mass'

    g = (0, 792, 1488, 2100, 2640, 3120) if L == 1 else (0, 720, 1340, 1860, 2280)
    discount = sum(g[sum(d & t == d for t in H)-1]
                   for e in H for d in sub(e, 2))
    charge = L*((6514 if L == 1 else 1978)*len(H)-discount)
    if charge <= 0:
        return 'paid'

    Q = [t for t in sub(z, 5-L) if any(not t & e for e in H)]
    extra = (3*sum((z ^ t) in Q for t in Q)//2 if L == 1
             else 3*matching(Q))
    if mass + extra > 89:
        return 'matching'
    print('shape', L, H, mass, extra, charge)
    return 'left'


def main():
    large_supports()
    for f in range(10, 57):
        d = max(15, kk(f, 3, -1), 16 if f >= 15 else 0)
        lower = 168-2*f-3*kk(28-d, 2, 1) + 3*max(0, 35-kk(56-f, 3, 1))
        assert lower >= 90
    for n in range(4, 8):
        rows = list(families(n))
        for L in ((1, 2) if n < 7 else (2,)):
            counts = Counter(test(L, H) for H in rows)
            print(n, L, len(rows), dict(counts), flush=True)


if __name__ == '__main__':
    main()

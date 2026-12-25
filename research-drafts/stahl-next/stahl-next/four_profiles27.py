"""Upper bounds only. See Coexistence.md, Four profile checks."""
from ten_ceiling import candidates, charges, caps, hm_room, hm_test
from triple_units import nonpair
from paid_centers import long_gap
from math import comb
from link import triangle

def test(n, z, W, k):
    ch, sl = charges(n, caps)
    counts = set()
    for r, c in candidates(n, W, k):
        j, d, a, u, l, f = r[2:]
        if l != k or f > {6: 2, 7: 4 if k else 7, 8: 8}[z] - k or u < n - 16 + k:
            continue
        U = u - k
        if U >= 2 and all((hm_room(r, c, ch, sl, i, min(i - 1, k), repeated=True) >= 0 for i in range(2, U + 1))):
            counts.add((u, 'rep'))
            continue
        for pen in {0: [(0,)], 1: [(0,), (0, 0)], 2: [(0,), (0, int(z == 7))] + ([(0, 0, 0)] if z == 8 else []), 3: [(0,), (0, 0), (0, 1, 1)]}[k]:
            if not hm_test(r, c, ch, sl, pen):
                continue
            h = len(pen) - 1
            m = n - U
            room = hm_room(r, c, ch, sl, U, h, pen[-1])
            if m <= 15:
                need = max(j - c - 3, 0)
                forced = j - c - room // (comb(m - 1, 4) - triangle(m) - nonpair(m))
                delta = room // long_gap(m)
                if delta <= 1 and (not need or forced >= need) and (u + 2 * (d + a + c) + 6 * delta + 3 * need < 42):
                    continue
            counts.add((u, str(h)))
    return sorted(counts)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    for z, W, bounds in [(6, 6, [14, 15]), (6, 7, [13, 14]),
                         (7, 7, [13, 15, 15]), (8, 8, [13, 14, 16, 17])]:
        for k, bound in enumerate(bounds):
            rows = test(27, z, W, k)
            assert all(u <= bound for u, h in rows)
            top = [h for u, h in rows if u == bound]
            if (z, k) in {(7, 1), (8, 2), (8, 3)}:
                assert set(top) <= {'1', '2'}
            print(z, W, k, bound, top)

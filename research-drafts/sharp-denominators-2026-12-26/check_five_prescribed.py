"""Check the nineteen roles, the sibling choice, and the four-index wiring."""

from itertools import product
from random import Random

(C, D, T, ZC, ZD, Z1, Z2, Z3, Z4, E1, F1, E2, F2, O1, O2, O3, O4, O5,
 Z5) = roles = tuple(range(19))
eta = (ZC, ZD, T, C, D, O1, O2, O3, O4, F1, E1, F2, E2, Z1, Z2, Z3, Z4, Z5, O5)
sigma = (E1, D, C, O1, T, O5, ZC, O2, Z2, ZD, Z1, O3, O4, Z3, Z4, Z5, F1, E2, F2)
rho = (C, Z5, D, T, O1, ZC, O5, ZD, O4, O2, O3, Z1, Z2, Z3, Z4, E1, F1, E2, F2)


def left(a, b):
    return tuple(a[i] for i in b)


def invert(a):
    return tuple(a.index(i) for i in range(len(a)))


def check_roles():
    for p in eta, sigma, rho:
        assert tuple(sorted(p)) == roles
    assert left(eta, eta) == roles
    assert {i for i in roles if sigma[i] == O5 or rho[i] == O5} == {Z1, Z2}
    assert sigma[O3] == Z5 and sigma[Z3] == O2
    for data in product((0, 1), repeat=6):
        a, b = (data[:3]+(0,)*10+(1,)*5+(0,),
                data[3:]+(0,)*10+(1,)*5+(0,))
        old = lambda i: (not a[sigma[i]] and not b[rho[i]])
        assert {i for i in roles if old(i)} == (
            {O1, O2, O3, O4, O5, Z5} |
            ({C} if not b[C] else set()) |
            ({D} if not a[D] else set()) |
            ({T} if not a[C] and not b[D] else set()))
        # Allow the two incoming positions of each free role to change
        # independently, even without preserving the sibling relation.
        for x1, x2, y1, y2 in product((0, 1), repeat=4):
            aa, bb = a[:O5]+(x1, x2), b[:O5]+(y1, y2)
            new = lambda i: (not aa[sigma[i]] and not bb[rho[i]])
            assert all(not new(i) or old(i) or
                       (eta[i] in (O1, O2) and new(eta[i])) for i in roles)
            if x2:
                assert old(O3) and not new(O3) and not new(Z3)
    for t, e in product(range(1, 9), range(3)):
        assert {(e+t) % 3, (e+t-1) % 3, (e+t-2) % 3} == {0, 1, 2}


def check_paths():
    rng = Random(44)
    k, r = 7, 11
    # Use cyclic exponents as indices for S. Randomize both wirings.
    def perm():
        return tuple(rng.sample(range(r), r))

    labels = []
    for s, lane in ((T, 0), (T, 2), (C, 1), (O3, 2)):
        a = list(roles)
        rng.shuffle(a)
        j = a.index(C)
        a[s], a[j] = a[j], a[s]
        labels.append((s, tuple(a), lane))
    wirings = {}

    def psi(t, g, e, i):
        p = tuple(range(r))
        g, e, i = left(rho, g), (e-1) % 3, (i+1) % k
        for h in range(t-1, 0, -1):
            p = left(wirings.setdefault((h, g, e, i), perm()), p)
            g = left(sigma, g)
        return p

    seen = set()
    power = roles
    for t in range(1, k+1):
        for label, i in product(labels, range(k)):
            s, row, lane = label
            g = left(invert(left(power, sigma)), row)
            e = (lane+t-1) % 3
            assert g[s] == T
            ends = [(g, e, i), (left(eta, g), (e+1) % 3, (i+2-t) % k)]
            positions = []
            for h, (gg, ee, ii) in enumerate(ends):
                x, y, path = perm(), perm(), psi(t, gg, ee, ii)
                order = left(invert(path), y)
                positions.append(order)
                p = left(x, invert(order))
                assert (t, gg, ee, ii) not in wirings
                wirings[t, gg, ee, ii] = p
                assert left(p, order) == x and left(path, order) == y
                u, v = (ii+t-1) % k, (ii+1) % k
                assert u == ((i+t-1) % k if h == 0 else (i+1) % k)
                if h == 0:
                    for index in x:
                        seen.add((label, u, index, v))
            assert len(set(left(positions[1], invert(positions[0])))) == r
        power = left(rho, power)
    assert len(seen) == len(labels)*k*k*r
    print(len(seen), "distinct array entries")


def check_reports():
    # A toy instance with deliberate spare slots and arbitrary repeated
    # values. Check the four sides with every possible report.
    k, R, r = 3, 2, 63
    rng = Random(197)
    words = list(product(range(2), repeat=4))
    shifts = {(a, b, z): rng.choice(words)
              for a, b, z in product(range(R), range(R), range(4))}
    tags = list(product(range(R), range(4), range(2)))*2
    tags += [None]*(r-len(tags))
    prescribed = {u: rng.choice(words)
                  for u in product(range(k), range(k), range(R), range(R), range(4))}
    slots = []
    for t, u in product(range(1, k+2), range(k)):
        v = (u+2-t) % k
        unused = [set(range(r)) for _ in range(4)]
        count = 0
        if t <= k:
            for a, b, j in product(range(R), range(R), range(4)):
                row = []
                for z in range(4):
                    code = prescribed[u, v, a, b, z][j] ^ shifts[a, b, z][j]
                    key = (a if z < 2 else b, j, code)
                    i = next(i for i in unused[z] if tags[i] == key)
                    unused[z].remove(i)
                    row.append(tags[i])
                slots.append((t % 2, u, v, row))
                count += 1
        spare = [sorted(lst, reverse=(j == 2)) for j, lst in enumerate(unused)]
        for i in range(r-count):
            row = [tags[m[i]] for m in spare]
            if t <= k:
                assert row[0] is None or row[2] is None
            slots.append((t % 2, u, v, row))
    checked = 0
    for (u, v, a, b, z), target in prescribed.items():
        parity = ((u+2-v) % k or k) % 2
        for report in words:
            shifted = tuple(x ^ y for x, y in zip(report, shifts[a, b, z]))
            collisions = 0
            for sign, left_u, right_u, row in slots:
                for j, tag in enumerate(row):
                    bit = True
                    if j in (0, 2):
                        bit = (tag is not None and
                               tag[0] == (a if j == 0 else b) and
                               (left_u == u if j == 0 else right_u == v))
                    if j == z:
                        bit = bit and tag is not None and shifted[tag[1]] != tag[2]
                    if (bit ^ parity) != 1-sign:
                        break
                else:
                    collisions += 1
            assert collisions == sum(x != y for x, y in zip(report, target))
            checked += 1
    print(len(slots), "sibling edges,", checked, "reports checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    check_roles()
    check_paths()
    check_reports()

"""Finite checks for the ten roles and the two-row digit edges."""

from collections import defaultdict
from itertools import product
from math import factorial, lcm
from random import Random


C, D, T, O1, O2, Z1, Z2, Z3, Z4, Z5 = roles = tuple(range(10))
sigma = (Z1, D, C, Z2, Z3, O1, O2, Z4, Z5, T)
rho = (C, Z2, D, Z1, Z3, Z4, Z5, O1, O2, T)
kappa = (Z1, Z2, T, Z3, Z4, C, D, O2, Z5, O1)


def left(a, b):
    return tuple(a[i] for i in b)


def inverse(a):
    return tuple(a.index(i) for i in roles)


def powers(a):
    out = [roles]
    while (p := left(a, out[-1])) != roles:
        out.append(p)
    return out


R = powers(rho)
L = lcm(6, len(R))


def check_roles():
    for p in sigma, rho, kappa:
        assert tuple(sorted(p)) == roles
    for bits in product((0, 1), repeat=10):
        c, d, t, c2, d2, t2, c1, d1, t1, z = bits
        a = (c, d, t, 1, 1, 0, 0, 0, 0, 0)
        a2 = (c2, d2, t2, 1, 1, 0, 0, 0, 0, 0)
        third = left((c1, d1, t1, 1, 1, 0, 0, 0, 0, 0), kappa)
        core = (0, 0, 0, 0, 0, 1, 1, z, 0, 1)
        for b in (third, core):
            available = tuple(1-max(a[sigma[i]], a2[rho[i]], b[i])
                              for i in roles)
            assert available == (1-c2, 1-d, (1-c)*(1-d2)*(1-b[T]),
                                 1, 1, 0, 0, 0, 0, 0)
    for e in range(3):
        for t in range(1, L+1):
            tp = t+L
            assert {(e+t-1) % 3, (e+1+tp) % 3, (e+t) % 3} == {0, 1, 2}
    for a, b in product((0, 1), repeat=2):
        assert {(a ^ i, b ^ j) for i, j in product((0, 1), repeat=2)} == \
               set(product((0, 1), repeat=2))


def check_masses():
    M, B, m = 3*factorial(10), 9, 511
    q = (m+1)//4
    for r0 in range(20):
        Q = 10**25+r0
        h0 = 6*(Q//20)
        a = Q//(10000*B*M*m*m)
        tau = m*m*a
        active = 14*B*(M//10)*tau
        target = [h0//3, h0//6, h0//6, h0//3]
        assert 2*h0+2*(h0//2)+h0//3+r0 == Q
        assert sum(target) == h0 and max(target)*2 <= h0-active
        for links in (1, 2):
            row = 2*q*m*a
            column = M//10 * row
            joint = ((2*q-1)**2+1)*a
            own = [2*(M//10)*tau-row-column+joint, column-joint,
                   row-joint, joint]
            digit = links*(M//10)*tau
            default = active-sum(own)-4*digit
            fill = [t-v-digit-(i == 2)*default
                    for i, (t, v) in enumerate(zip(target, own))]
            assert min(own+fill+[default]) >= 0
            assert sum(fill) == h0-active


def check_edges():
    # Toy parameters chosen to leave spare slots in each residue.
    # Use exponents modulo m to implement S, so every index starts at zero.
    m, n, alphabet = 511, 12, 4
    rng = Random(209)
    labels = []
    for s, e in ((T, 0), (T, 1), (T, 0), (C, 2)):
        d = list(roles)
        rng.shuffle(d)
        j = d.index(C)
        d[j], d[s] = d[s], d[j]
        labels.append((s, tuple(d), e))
    assert len(set(labels)) == len(labels)
    slots = defaultdict(list)
    edges = []
    answers = {}

    def folded(a, col):
        return 2*(a-1)+(col > n//2)

    for lab in labels:
        for a, col, part in product(range(1, n//2+1), range(1, n+1), range(2)):
            parity = (a+col) % 2
            residue = 2*rng.randrange(L//2)+parity
            edge = len(edges)
            edges.append([None, None])
            for end, address in enumerate((folded(a, col), col-1)):
                value = rng.randrange(alphabet)
                answers[lab, a, 1-end, col, part] = value
                slots[lab, end, address, residue].append((part, value, edge))
    occupied = [set(), set()]
    lookup = {}
    for (lab, end, address, residue), items in slots.items():
        s, d, e = lab
        g = left(inverse(left(R[(residue-1) % len(R)], sigma)), d)
        assert g[s] == T
        for j, (part, value, edge) in enumerate(sorted(items)):
            t = (residue or L)+j*L
            assert 1 <= t <= m
            pos = g if end else left(kappa, g)
            lane = (e+1-end) % 3
            i = (address+1-t) % m
            assert (pos, lane, t, i) not in occupied[end]
            occupied[end].add((pos, lane, t, i))
            lookup[lab, end, address, t] = part, value
            # Follow the actual row and column paths from this vertex.
            d1 = left(R[(t-1) % len(R)], left(sigma, pos))
            assert d1[s] == C
            u = (i+t-1) % m
            v = (i+1) % m
            assert u == address
            edges[edge][end] = s, (s, d1, lane), u, v, t % 2
    assert len(edges) == len(labels)*n*n
    count = 0
    for lab, a, side, col in product(labels, range(1, n//2+1), range(2),
                                      range(1, n+1)):
        s = lab[0]
        correct = tuple(answers[lab, a, side, col, j] for j in range(2))
        parity = (a+col) % 2
        addresses = folded(a, col), col-1
        for report in product(range(alphabet), repeat=2):
            collisions = 0
            for edge in edges:
                if edge[0][0] != s:
                    continue
                for end, (_, rowlab, u, v, sign) in enumerate(edge):
                    x = addresses[end]
                    U = (not end or rowlab == lab) and x == u
                    if (U ^ parity) != 1-sign:
                        break
                    t = (2+x-v) % m or m
                    part, value = lookup.get((lab, end, x, t), (0, 0))
                    V = (side == end) or report[part] != value
                    if (V ^ parity) != 1-sign:
                        break
                else:
                    collisions += 1
            assert collisions == sum(x != y for x, y in zip(report, correct))
            count += 1
    print(f"{len(edges)} digit edges, {count} reports checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    check_roles()
    check_masses()
    check_edges()

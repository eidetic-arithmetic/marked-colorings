"""Finite checks for the path switches and twelve-role matchings in four-linear.tex."""

from itertools import product


def maxima(h, left, right, blocked):
    """All internal maxima on a binary path with two prescribed pins."""
    states = {left: (0, [0])}
    for i in range(2*h):
        new = {}
        for prev, (score, masks) in states.items():
            for x in (0, 1):
                if x and (prev or blocked >> i & 1 or (i == 2*h-1 and right)):
                    continue
                val = score+x
                if x not in new or val > new[x][0]:
                    new[x] = val, []
                if val == new[x][0]:
                    new[x][1].extend(mask | x << i for mask in masks)
        states = new
    best = max(score for score, _ in states.values())
    return {a for score, masks in states.values() if score == best for a in masks}


def check_switches(h):
    count = 0
    odd = sum(1 << (2*i) for i in range(h))
    for left in (0, 1):
        full = odd << left
        assert maxima(h, left, 1-left, 0) == {full}
        patterns = maxima(h, left, left, 0)
        switches = set()
        for i in range(h+1-left):
            prefix = (1 << (2*i))-1
            suffix = ~((1 << (2*(i+left)))-1)
            y = (full & prefix) | ((3*odd ^ full) & suffix)
            switches.add(y)
            monitors = {2*i+left-1, 2*i+left} & set(range(2*h))
            m = sum(1 << j for j in monitors)
            assert {b for b in patterns if not b & m} == {y}
            for j in monitors:
                pin = j % 2
                after = maxima(h, pin, 1-pin, 1 << j)
                assert all(b.bit_count() < h for b in after)
            count += 1
        assert switches == patterns
    return count


def check_pairs(h):
    count = 0
    for offset, second in product(range(4), range(2)):
        pairs = [(2*j+1-second, 2*j+second) for j in range(offset, h, 4)]
        for bits in product(range(4), repeat=len(pairs)):
            blocked = (1 << (2*h))-1
            intended = monitors = 0
            for (i, j), uv in zip(pairs, bits):
                u, v = uv >> 1, uv & 1
                a, b = (u, 1-v) if second else (v, 1-u)
                if not a:
                    blocked ^= 1 << i
                    intended |= 1 << i
                if not b:
                    blocked ^= 1 << j
                if u*v:
                    intended |= 1 << j
                monitors |= 1 << j
            patterns = maxima(h, 0, 0, blocked)
            assert intended in patterns
            for z in patterns - {intended}:
                gain, loss = z & ~intended, intended & ~z
                assert gain and not gain & ~monitors and not loss & monitors
                assert gain.bit_count() == loss.bit_count()
            count += 1
    return count


X, Y, Z = range(3)
A = {Y: (0, 1), Z: (2, 3)}
T = {(v, i): 4+4*(v-1)+i for v in (Y, Z) for i in range(4)}
S = {Y: 0, Z: 1}
N, D, P = (2, 3, 4), 5, (6, 7, 8, 9, 10, 11)
roles = set(range(12))


def complete(edges):
    perm = dict(edges)
    assert len(perm) == len(set(perm.values())) == len(edges)
    perm.update(zip(sorted(roles-set(perm)), sorted(roles-set(perm.values()))))
    assert set(perm) == set(perm.values()) == roles
    return perm


def matchings(j):
    wires = {}
    for v, w in ((Y, Z), (Z, Y)):
        active = {T[Y, j], T[Z, j]}
        wires[v, X] = complete([
            (S[Y], T[Y, j]), (S[Z], T[Z, j]),
            *zip(P, sorted(set(T.values())-active)),
            *zip(N[:2], A[v]), *zip((N[2], D), A[w])])
        wires[X, v] = complete([*zip(A[v], N[:2]), (T[w, j], N[2]), (T[v, j], D)])
        wires[w, v] = complete([(N[0], D), *zip(P[:5], (*N, *S.values()))])
    return wires


def check_roles():
    # Possible departures on each parity over all choices of signal bits.
    count = 0
    for j in range(4):
        wires = matchings(j)
        for v, w in ((Y, Z), (Z, Y)):
            to_x = wires[v, X]
            assert {to_x[u] for u in (*P, *S.values(), D)}.isdisjoint(A[v])
            assert {to_x[u] for u in P} == set(T.values())-{T[v, j], T[w, j]}
            assert all(to_x[S[z]] == T[z, j] for z in (Y, Z))
            from_x = wires[X, v]
            assert {from_x[u] for u in (*A[v], T[v, j], T[w, j])} == {*N, D}
            assert from_x[T[v, j]] == D and from_x[T[w, j]] == N[2]
            from_w = wires[w, v]
            assert D in {from_w[u] for u in N}
            assert {from_w[u] for u in (*N, *S.values())}.isdisjoint({*N, *S.values()})
            count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    print(sum(check_switches(h) for h in range(1, 13)), "monitored switches")
    print(sum(check_pairs(h) for h in range(1, 13)), "active-pair words")
    print(check_roles(), "role matching cases")

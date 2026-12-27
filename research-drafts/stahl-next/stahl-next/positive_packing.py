"""Packing the four residual components. See Positive-Packing.md."""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product, permutations
from math import comb

from terminal_accounting import TOP, bits, options, sub
from triple_shapes import families, matching


def weak_triples():
    left = set()
    for n in range(4, 8):
        for H in families(n):
            for L in ((1, 2) if n < 7 else (2,)):
                z = (1 << (9-L))-1
                d = {t for e in H for t in sub(e, 2)}
                g = sum(t not in H and any(v & t == v for v in d)
                        for t in sub(z, 3))
                mass = L*len(H) + 3*g
                if mass >= 90:
                    continue
                discount = ((0, 792, 1488, 2100, 2640, 3120)
                            if L == 1 else (0, 720, 1340, 1860, 2280))
                charge = (6514 if L == 1 else 1978)*len(H) - sum(
                    discount[sum(t & v == v for t in H)-1]
                    for e in H for v in sub(e, 2))
                if charge <= -734*len(H) or charge > 0:
                    continue
                Q = [t for t in sub(z, 5-L) if any(not t & e for e in H)]
                extra = (3*sum((z ^ t) in Q for t in Q)//2 if L == 1
                         else 3*matching(Q))
                if mass+extra <= 89:
                    left.add((L, H))
    assert left == {(2, (7, 11, 13, 14)), (2, (14, 22, 25, 26, 28)),
                    (2, (97, 98, 100, 104, 112))}
    print('weak triples', sorted(left), flush=True)


def trees():
    for k in (3, 4, 5, 6):
        for b in range(1, 7-k):
            r = 6-k-b
            for f, d, g in options(4, b):
                count = {(4, 1, 0): (k+1)*g, (3, 2, 0): d*(comb(k+1, 2)-k),
                         (3, 1, 1): (k+1)*d*r}
                key = b, k-1, r
                count[key] = max(count.get(key, 0), k*f)
                assert sum(count.values()) >= 90


def family(h=(15,), j=(3,), u=(1,)):
    blocks, offset = [], 0
    for row in (h, j, u):
        blocks.append({v << offset for v in row})
        offset += max(row).bit_length()

    def swap(x, a, b):
        return x ^ a ^ b if bool(x & a) != bool(x & b) else x

    groups = defaultdict(int)
    for a in bits(TOP):
        b = next(t for t in bits(TOP) if all(
            {swap(x, a, t) for x in row} == row for row in blocks))
        groups[b] |= a
    forced, members = {}, set()

    def put(z, k):
        assert forced.get(z, k) == k
        forced[z] = k

    for row in product(*blocks):
        v = sum(row)
        C = TOP ^ v
        put(C, 0)
        members.add(C)
        for T in product(*map(bits, row)):
            B = v ^ sum(T)
            for i, t in enumerate(T):
                put(B ^ t, i+1)
            for x in bits(C):
                k = next((i+1 for i, t in enumerate(T)
                          if (row[i] ^ t ^ x) in blocks[i]), 0)
                put(B ^ x, k)
    return tuple(sorted(groups.values(), key=int.bit_count)), forced, members


SHAPES = {
    'A': family((13, 14), (7,)),
    'B': family((15, 23)),
    'C': family(j=(3, 5)),
    'D': family(j=(3, 6, 12)),
    'E': family((7,), (7,)),
    'F': family(),
    'G': family((7,), (3,), (3,)),
    'H': family((7,), (7,), (1, 2)),
    'I': family((7, 11, 13, 14), (7,), (1, 2)),
    'J': family((14, 22, 25, 26, 28), (7,), (1, 2)),
    'K': family((97, 98, 100, 104, 112), (7,), (1, 2)),
}
DEBT = dict(A=11444, B=5348, C=1748, D=822, E=6514, F=2674, G=12514, H=3956)


def bijections(target, source):
    """One placement for each matrix of group intersection sizes."""
    sizes = tuple(a.bit_count() for a in target)

    def recur(i, used, perm):
        if i == len(source):
            yield perm
            return

        def distribute(j, total, pick):
            if j == len(target):
                if not total:
                    yield pick
                return
            lower = max(0, total-sum(sizes[j+1:])+sum(used[j+1:]))
            upper = min(total, sizes[j]-used[j])
            for w in range(lower, upper+1):
                yield from distribute(j+1, total-w, (*pick, w))

        for take in distribute(0, source[i].bit_count(), ()):
            points = [z for j, a in enumerate(target)
                      for z in bits(a)[used[j]:used[j]+take[j]]]
            p = perm.copy()
            p.update(zip(bits(source[i]), points))
            yield from recur(i+1, tuple(a+b for a, b in zip(used, take)), p)

    yield from recur(0, (0,)*len(target), {})


def placements(first, second):
    target, f, J = SHAPES[first]
    source, g, K = SHAPES[second]
    M = {z for z, i in f.items() if not i}
    N = {z for z, i in g.items() if not i}
    excluded = {i: {w for z, j in f.items() if i == j for w in sub(TOP ^ z, 5)}
                for i in (1, 2, 3)}
    for p in bijections(target, source):
        def move(z):
            return sum(p[x] for x in bits(z))

        active = {move(z) for z in K}
        if active & J:
            continue
        extra = set()
        for z in N:
            t = move(z)
            if f.get(t):
                break
            if t not in M:
                extra.add(t)
                if len(extra)+len(M) > 89:
                    break
        else:
            labels = {move(z): k for z, k in g.items() if k}
            if M.isdisjoint(labels) and any(
                    all(f.get(z, perm[k-1]) == perm[k-1] and
                        z not in excluded[perm[k-1]] for z, k in labels.items())
                    for perm in permutations((1, 2, 3))):
                yield extra, active


def candidates(f, M, Y):
    excluded = {i: {w for z, j in f.items() if i == j for w in sub(TOP ^ z, 5)}
                for i in (1, 2, 3)}
    rows = []
    for S in sub(TOP, 6):
        faces = set(sub(S, 5))
        if not faces & Y or any(f.get(z) for z in faces):
            continue
        palette = [set(sub(TOP ^ S, 5)) - M - excluded[i] for i in (1, 2, 3)]
        if any(len(set(row)) == 3 for row in product(*palette)):
            rows.append((faces & Y, faces-M))
    return rows


def ordinary(Y, rows, remaining, extra):
    """Lower bound on the number of sites not in any realized bad row."""
    incidence = Counter(z for old, _ in rows if len(old) == 3 for z in old)
    best = 0
    for threshold, one in ((8, 1), (3, 1), (3, Fraction(9, 11))):
        weight = {z: (0 if incidence[z] >= threshold else
                      one if incidence[z] == 1 else 1) for z in Y}
        gain = [(sum(weight[z] for z in old), new-extra) for old, new in rows]
        degree = Counter(z for value, new in gain if value for z in new)
        items = []
        for value, new in gain:
            if not value:
                continue
            cost = sum((Fraction(1, degree[z]) for z in new), Fraction(0))
            items.append((cost/value, value, cost))
        lower = sum(weight.values())
        budget = remaining-len(extra)
        for ratio, value, cost in sorted(items):
            if cost > budget:
                lower -= budget/ratio
                break
            lower -= value
            budget -= cost
        best = max(best, -(-lower // 1))
    return int(best)


def mask(sites):
    return sum(1 << z for z in sites)


def expand(groups, reps):
    """Undo the target-side symmetry after fixing one partner."""
    pool = set()
    used = set().union(*(sites | members for _, sites, members in reps))
    for row in product(*(permutations(bits(a)) for a in groups)):
        p = {x: y for a, images in zip(groups, row) for x, y in zip(bits(a), images)}
        point = {z: 1 << sum(p[x] for x in bits(z)) for z in used}
        for name, sites, members in reps:
            pool.add((name, sum(point[z] for z in sites), sum(point[z] for z in members)))
    return sorted(pool)


def check(first):
    groups, f, J = SHAPES[first]
    M = {z for z, k in f.items() if not k}
    Y = M-J
    occupied = mask(M)
    remaining = 89-len(M)
    rows = candidates(f, M, Y)
    alone = ordinary(Y, rows, remaining, set())
    assert 734*alone >= DEBT[first]

    # A weakly negative pair tree has all its members off a four-set
    # and all other compulsory sites using three of the four points.
    for t in (3, 4, 5, 6):
        bound = 84-3*t-4*comb(6-t, 2)
        for p in sub(TOP, 4):
            if (first in 'CD' and p == 15) or (first == 'B' and t == 3 and p in (15, 23)):
                assert all(z & p for z in Y)
                continue
            overlap = sum((z & p).bit_count() == 3 for z in M)
            overlap += min(t, sum(z & p == 0 for z in M))
            assert len(M)+bound-overlap >= 90

    reps = []
    weak = 0
    for second in SHAPES:
        for sites, members in placements(first, second):
            if second in DEBT:
                reps.append((second, sites, members))
            else:
                assert not members & Y
                weak += 1
    pool = expand(groups, reps)

    def cost(name, active):
        return DEBT[name]+734*(active & occupied).bit_count()

    def best(used, active, choices, fcount):
        value = 0
        while choices:
            k, further, members = choices.pop()
            if (members & active or (used | further).bit_count() > remaining
                    or (k == 'F' and fcount == 3)):
                continue
            total = cost(k, members) + best(
                used | further, active | members, choices.copy(), fcount+(k == 'F'))
            value = max(value, total)
        return value

    margins = []
    for name, extra, members in reps:
        used = mask(extra)
        active = mask(members)
        choices = [(k, s, a) for k, s, a in pool if not a & active
                   and s.bit_count() <= len(extra) and (s | used).bit_count() <= remaining]
        bill = DEBT[first] + cost(name, active)
        bill += best(used, active, choices, int(name == 'F'))
        margin = 734*ordinary(Y, rows, remaining, extra)-bill
        assert margin >= 0
        margins.append(margin)
    print(first, len(M), len(rows), alone, len(reps), weak, len(pool), min(margins),
          flush=True)


if __name__ == '__main__':
    weak_triples()
    trees()
    for name in 'ABCD':
        check(name)

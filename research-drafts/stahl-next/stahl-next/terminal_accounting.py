"""Terminal components with a nonsingleton swap. See Terminal-Accounting.md."""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod


TOP = 4095
A, B = (4, 2, 1), (3, 3, 1)


@lru_cache(None)
def bits(m):
    return tuple(1 << i for i in range(12) if (m >> i) & 1)


@lru_cache(None)
def sub(m, k):
    return tuple(map(sum, combinations(bits(m), k)))


@lru_cache(None)
def kk(n, k, change):
    """Change the lower indices in the binomial expansion at rank k."""
    if not n:
        return 0
    assert k > 0
    t = k
    while comb(t+1, k) <= n:
        t += 1
    return comb(t, k+change) + kk(n-comb(t, k), k-1, change)


def options(s, b):
    if s == 1:
        return [(b+1, 1, 0)]
    n = s+b
    total = comb(n, s)
    out = []
    for f in range(b+1, min(total, 89)+1):
        d = max(s+b*(s-1), kk(f, s, -1))
        missing = comb(n, s-1)-d
        g = max(0, total-kk(missing, s-1, 1)-f)
        if b >= 2:
            missing = comb(n, b-1)-kk(f, b, -1)
            g = max(g, total-kk(missing, b-1, 1)-f)
        out.append((f, d, g))
    return out


def mass(s, b, rows):
    r = 5-sum(b)
    f, d, g = zip(*rows)
    m = prod(f)
    if m >= 90:
        return m
    count = defaultdict(int)

    def add(profile, j, value):
        key = (*profile, j)
        count[key] = max(count[key], value)

    add(b, r, sum(g[i]*m//f[i] for i in range(3)))
    for i in range(3):
        add([x-1+(i == j) for j, x in enumerate(s)], 0, g[i]*prod(d)//d[i])
    add([x-1 for x in s], 1, r*prod(d))
    bound = m+sum(count.values())
    if bound >= 90 or not r:
        return bound
    costs = []
    for c in product(*(range(5-t) for t in b)):
        if sum(c) != r:
            continue
        extra = 0
        for i in range(3):
            p = tuple(t+(i == j) for j, t in enumerate(b))
            extra += Fraction(c[i]*s[i]*m, b[i]+1)-count[(*p, r-1)]
        costs.append(extra)
    return bound+max(0, min(costs))


def parameters(s):
    for b in product(range(5), repeat=3):
        if sum(b) > 5 or b[0]+b[1] == 0:
            continue
        if s == A and (b[2] or b[1] == 4):
            continue
        if s == B and (b[0] < b[1] or b[2] >= 3):
            continue
        ranges = product(*(options(i, j) for i, j in zip(s, b)))
        sizes = {tuple(row[0] for row in rr) for rr in ranges if mass(s, b, rr) < 90}
        if not sizes:
            continue
        if s == B and b[0] == 4:
            assert b == (4, 0, 1) and min(f[0] for f in sizes) >= 29
            print('dense', b, len(sizes))
            continue
        yield b, sizes


def candidates(s, b):
    ground = (1 << (s+b))-1
    if b == 0:
        yield (0,)
    elif s == 1:
        yield sub(ground, b)
    elif b == 1:
        for f in range(2, s+2):
            yield bits(ground)[:f]
    elif s == b == 3:
        # At most one of each complementary pair.
        edges = [(z, ground ^ z, 0) for z in sub(ground, b) if z < (ground ^ z)]
        for row in product(*edges):
            f = tuple(sorted(filter(None, row)))
            if len(f) >= 4:
                yield f
    else:
        assert s+b <= 6
        sites = sorted(sub(ground, b))
        for f in range(b+1, len(sites)+1):
            yield from combinations(sites, f)


@lru_cache(None)
def families(s, b):
    if b <= 1 or s == 1:
        return tuple(candidates(s, b))
    ground = (1 << (s+b))-1
    seen, out = set(), []
    for f in candidates(s, b):
        if f in seen or any(all(z & x for z in f) for x in bits(ground)):
            continue
        for perm in permutations(bits(ground)):
            seen.add(tuple(sorted(sum(perm[x.bit_length()-1] for x in bits(z))
                                  for z in f)))
        reached = {f[0]}
        while True:
            new = {z for z in f if any((z ^ y).bit_count() <= 2 for y in reached)}
            if new == reached:
                break
            reached = new
        if len(reached) == len(f):
            out.append(f)
    return tuple(out)


def products(s, b, sizes):
    blocks, shift = [], 0
    for k, t in zip(s, b):
        blocks.append(((1 << (k+t))-1) << shift)
        shift += k+t
    fixed = TOP ^ sum(blocks)
    if s == B and b[0] == 3:
        assert b == (3, 0, 2)
    for fs in product(*(families(k, t) for k, t in zip(s, b))):
        if tuple(map(len, fs)) in sizes:
            f = [tuple(x << (bits(p)[0].bit_length()-1) for x in seq)
                 for p, seq in zip(blocks, fs)]
            yield blocks, fixed, f


def compatible(missed, color):
    if len(missed) >= 90:
        return False
    for i, group in enumerate(color):
        if group & (missed | color[i-1]):
            return False
        if any(v in group for w in group for v in sub(TOP ^ w, 5)):
            return False
    return True


def core(s, b, blocks, fixed, f):
    missed, active, rainbow = set(), set(), set()
    color = [set(), set(), set()]
    swaps = [0, 0, 0]
    rows = []
    for y in product(*f):
        c = fixed | sum(y)
        active.add(c)
        p = tuple(t ^ w for t, w in zip(blocks, y))
        rows.append((c, p, y))
        for i, group in enumerate(p):
            for t in bits(group):
                for j, part in enumerate(y):
                    for x in bits(part):
                        if i != j:
                            color[i].add(c ^ x ^ t)
                        elif (part ^ x ^ t) in f[i]:
                            swaps[i] += 1
                        else:
                            missed.add(c ^ x ^ t)
        for reps in product(*map(bits, p)):
            w = TOP ^ c ^ sum(reps)
            rainbow.add(w)
            for i, t in enumerate(reps):
                color[i].add(w | t)
            for x in bits(c):
                for i, part in enumerate(y):
                    if (x & part) and (part ^ x ^ reps[i]) in f[i]:
                        color[i].add(w | x)
                        break
                else:
                    missed.add(w | x)
    if missed & active or not compatible(missed | active, color):
        return
    n = len(active)
    if s == A:
        debt = n*(2674-240*comb(b[1], 2))-1080*swaps[1]
    else:
        debt = n*(6514-2160*b[2]-180*(comb(b[0], 3)+comb(b[1], 3)))
        debt -= 360*(swaps[0]+swaps[1])
        if not b[1]:
            debt -= n*(0, 216, 864)[b[2]]
    if debt > 0:
        return missed | active, color, active, rainbow, rows, debt


def assignments(b, f, fixed, rows):
    # The two possible varying factors have indices h and 2.
    assert not (b[0] and b[1])
    h = 1 if b[1] else 0
    options = set()
    for i, j in ((h, 2), (2, h)):
        for values in product((j, 1-h), repeat=len(f[i])):
            by = dict(zip(f[i], values))
            options.add(tuple(by[y[i]] for _, _, y in rows))
    yield from combinations_with_replacement(sorted(options), len(bits(fixed)))


def extend(s, b, f, fixed, info):
    initial, colors, active, rainbow, rows, debt = info
    for masks in assignments(b, f, fixed, rows):
        cost = debt
        for values in zip(*masks):
            c = tuple(t+values.count(i) for i, t in enumerate(b))
            if max(c) > 4:
                cost = -1
                break
            if s == A:
                cost -= 240*(comb(c[1], 2)-comb(b[1], 2))+960*c[2]
            else:
                cost -= 180*sum(comb(c[i], 3)-comb(b[i], 3) for i in (0, 1))
                cost -= 1080*(c[2]-b[2])
        if cost <= 0:
            continue

        # Test the single active layer criterion on a full balanced factor.
        if any(b[i] > 0 and s[i] == b[i]+1 and len(f[i]) == comb(s[i]+b[i], b[i])
               and all(i not in mask for mask in masks) for i in range(3)):
            continue

        missed, color, singleton = set(initial), list(map(set, colors)), set()
        for x, mask in zip(bits(fixed), masks):
            for (c, p, _), i in zip(rows, mask):
                for j, group in enumerate(p):
                    for t in bits(group):
                        z = c ^ x ^ t
                        if i == j:
                            missed.add(z)
                            if i == 2:
                                singleton.add(z)
                        else:
                            color[j].add(z)
        cost -= (1800 if s == A else 1356)*len(singleton)
        if cost > 0 and compatible(missed, color):
            yield cost, missed, color, active, rainbow


def ordinary(missed, color, active):
    known = missed-active
    any_color = set.union(*color)
    possible = []
    for u in {v | x for v in known for x in bits(TOP ^ v)}:
        if any(t in any_color for t in sub(u, 5)):
            continue
        if any(not any(all(q & z for q in group) for z in sub(TOP ^ u, 5))
               for group in color):
            continue
        possible.append(u)
    degree = Counter(z for u in possible for z in sub(u, 5) if z not in missed)
    prices, touched = [], set()
    for u in possible:
        faces = sub(u, 5)
        value = sum(t in known for t in faces)
        touched.update(t for t in faces if t in known)
        # 420 is divisible by every possible positive degree, at most 7.
        weight = sum(420//degree[t] for t in faces if t not in missed)
        prices.append((Fraction(weight, value), weight, value))
    budget = 420*(89-len(missed))
    total = 0
    for _, weight, value in sorted(prices):
        if weight > budget:
            total += (budget*value)//weight
            break
        total += value
        budget -= weight
    return len(known)-min(total, len(touched))


def check(cost, missed, color, active, rainbow):
    owned = rainbow | {z ^ x for z in active for x in bits(z)}
    multiplicities = sorted(sum((v ^ x) in owned for x in bits(v))
                            for v in missed-active)
    assert multiplicities[0] > 0
    count = ordinary(missed, color, active)
    slots = sum(multiplicities[:count])
    assert 135*slots >= cost
    return 135*slots-cost


def main():
    for s in (A, B):
        for b, sizes in parameters(s):
            products_tried, kept, results = 0, 0, []
            for blocks, fixed, f in products(s, b, sizes):
                products_tried += 1
                info = core(s, b, blocks, fixed, f)
                if info:
                    kept += 1
                    for row in extend(s, b, f, fixed, info):
                        results.append(check(*row))
            print(''.join(map(str, s)), ''.join(map(str, b)), len(sizes),
                  products_tried, kept, len(results), min(results, default='-'),
                  flush=True)


if __name__ == '__main__':
    main()

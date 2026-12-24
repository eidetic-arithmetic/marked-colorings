"""Large maximal nonstar intersecting four-families on eleven through thirteen points.

See eleven.md. Point subsets are bit masks. Within Links we also use a
second kind of mask, indexing the triples in the list T.
"""
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import sys


def subsets(n, k):
    return sorted(sum(1 << i for i in t) for t in combinations(range(n), k))


def bits(x):
    while x:
        v = x & -x
        yield v.bit_length() - 1
        x -= v


def relabel(n, sets):
    """Return a permuted copy. Collect points interchangeable by transposition."""
    sets = set(sets)
    cells = []
    for i in range(n):
        a = 1 << i
        for cell in cells:
            b = 1 << cell[0]
            if all((x ^ a ^ b) in sets for x in sets if (x & (a | b)) in (a, b)):
                cell.append(i)
                break
        else:
            cells.append([i])
    types = defaultdict(list)
    for cell in cells:
        degree = sum(s >> cell[0] & 1 for s in sets)
        types[-degree, -len(cell)].append(cell)
    best = None
    for groups in product(*(permutations(types[k]) for k in sorted(types))):
        order = [i for g in groups for c in g for i in c]
        p = [1 << order.index(i) for i in range(n)]
        image = tuple(sorted(sum(p[j] for j in bits(x)) for x in sets))
        if best is None or image < best:
            best = image
    return best


class Links:
    def __init__(self, n):
        self.n = n
        self.T = subsets(n, 3)
        self.index = {x: 1 << i for i, x in enumerate(self.T)}
        self.disjoint = [sum(self.index[y] for y in self.T if not x & y)
                         for x in self.T]
        self.full = (1 << len(self.T)) - 1

    def values(self, f):
        return [self.T[i] for i in bits(f)]

    def meet(self, f):
        out = self.full
        for i in bits(f):
            out &= ~self.disjoint[i]
        return out

    def empty_intersection(self, family):
        common = (1 << self.n)-1
        for i in bits(family):
            common &= self.T[i]
            if not common:
                return True
        return False

    def closed(self, low, half, require_empty=False):
        """Grow closed A, retaining |I(A)| >= low and optionally |A| <= |I(A)|."""
        seen, queue = {0}, [0]
        for a in queue:
            b = self.meet(a)
            if a:
                yield a, b
            # Adjoin one new triple to A, compute the new opposite
            # side D, then take the closure C = I(D).
            for d in {b & ~self.disjoint[i] for i in bits(self.full ^ a)}:
                if d.bit_count() < low:
                    continue
                # The opposite link can only shrink as we grow A.
                if require_empty and not self.empty_intersection(d):
                    continue
                c = self.meet(d)
                if half and c.bit_count() > d.bit_count():
                    continue
                r = sum(self.index[t] for t in relabel(self.n, self.values(c)))
                if r not in seen:
                    seen.add(r)
                    queue.append(r)
        print(self.n, "points outside transversal,", len(seen), "closed states")


def two(cut=68, n=11):
    links = Links(n-2)
    a, b = 1 << (n-2), 1 << (n-1)
    both = [s | a | b for s in subsets(n-2, 2)]
    need = cut-len(both)
    for p, q in links.closed((need+1)//2, True):
        if p.bit_count() + q.bit_count() >= need:
            yield both + [t | a for t in links.values(p)] + [t | b for t in links.values(q)]


def cross(neighbors, threshold):
    """Maximal pairs with no conflicts across, up to swapping the sides."""
    full = (1 << len(neighbors)) - 1

    def go(a, b, start):
        if a.bit_count() + b.bit_count() >= threshold:
            yield a, b
        for j in bits((full ^ a) & (-1 << start)):
            d = b & ~neighbors[j]
            if 2 * d.bit_count() < threshold:
                continue
            c = a
            for i in bits(full ^ a):
                if not neighbors[i] & d:
                    c |= 1 << i
            # Require j to be the least new item and keep the smaller side first.
            if c.bit_count() <= d.bit_count() and not (c ^ a) & ((1 << j) - 1):
                yield from go(c, d, j + 1)

    forced = sum(1 << j for j, n in enumerate(neighbors) if not n)
    yield from go(forced, full, 0)


def primary_size(r, height):
    """Kruskal--Katona using the first complementary sets in colex order."""
    pairs = set(subsets(r, 2))
    for i, x in enumerate(subsets(r, r-3), 1):
        pairs = {e for e in pairs if e & x != e}
        if i+len(pairs) >= height:
            return i
    raise ValueError("height exceeds the full triple count")


def three(cut=68, n=11):
    r = n-3
    height = (cut-r+2)//3
    links = Links(r)
    pairs = subsets(r, 2)
    single = [1 << i for i in range(r, n)]
    cover = sum(single)
    count = 0
    for j, p in links.closed(primary_size(r, height), False):
        P, J = links.values(p), links.values(j)
        if any(all(t >> i & 1 for t in J) for i in range(r)):
            continue
        E = [e for e in pairs if all(t & e for t in P)]
        h = len(P) + len(E)
        if h < height:
            continue
        count += 1
        # The two sides are Q plus the pairs hitting R, and vice versa.
        choices = J + pairs
        neighbors = [sum(1 << i for i, y in enumerate(choices)
                         if not x & y and (x.bit_count() == 3 or y.bit_count() == 3))
                     for x in choices]
        for a, b in cross(neighbors, cut - r - h):
            Q, R = [[x for i, x in enumerate(J) if m >> i & 1] for m in (a, b)]
            U, V = [[pairs[i] for i in bits(m >> len(J))] for m in (b, a)]
            if not Q or not R or len(Q) + len(U) > h or len(R) + len(V) > h:
                continue
            # P itself must already contain every admissible triple.
            if any(all(x & t for t in Q + R + E) for x in links.values(links.full ^ p)):
                continue
            f = [cover | (1 << i) for i in range(r)]
            for v, family, edges in zip(single, (P, Q, R), (E, U, V)):
                f.extend(t | v for t in family)
                f.extend(e | (cover ^ v) for e in edges)
            if all(any(not x & y for y in f) for x in subsets(n, 2)):
                yield f
    print(count, "primary links")


def generate(cut=68, n=11):
    assert (n, cut) in ((11, 67), (11, 68), (12, 81), (13, 90))
    ground = subsets(n, 4)
    for tau, pool in [(2, two), (3, three)]:
        seen = set()
        for f in pool(cut, n):
            assert len(f) >= cut
            z = relabel(n, f)
            if z in seen:
                continue
            seen.add(z)
            assert len(set(z)) == len(f)
            assert all((x in z) == all(x & y for y in z) for x in ground)
            for k in [tau - 1, tau]:
                assert any(all(x & y for y in z) for x in subsets(n, k)) == (k == tau)
            yield tau, z
        print("Covering number", tau, sorted(Counter(map(len, seen)).items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    assert len(sys.argv) in (2, 3)
    cut = int(sys.argv[2]) if len(sys.argv) == 3 else 68
    n = {67: 11, 68: 11, 81: 12, 90: 13}[cut]
    types = sorted(generate(cut, n), key=lambda item: (-len(item[1]), item[1]))
    assert len(types) == {67: 296, 68: 293, 81: 278, 90: 721}[cut]
    with open(sys.argv[1], "w", encoding="ascii") as out:
        for tau, f in types:
            print(tau, len(f), *f, file=out)

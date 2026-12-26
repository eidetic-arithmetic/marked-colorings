"""Two finite checks for Protected-Pair.md. Run with Python 3.10+."""

from itertools import permutations


def subsets(n, r):
    return [x for x in range(1 << n) if x.bit_count() == r]


V = subsets(10, 5)


def mask(test):
    return sum(1 << i for i, x in enumerate(V) if test(x))


def below(a, b):
    return all((a & ((1 << t) - 1)).bit_count()
               >= (b & ((1 << t) - 1)).bit_count() for t in range(1, 11))


def indices(u):
    while u:
        x = u & -u
        u ^= x
        yield x.bit_length() - 1


def union(table, u):
    value = 0
    for i in indices(u):
        value |= table[i]
    return value


def check_boundary():
    lo = [mask(lambda a: below(a, b)) for b in V]
    hi = [mask(lambda b: below(a, b)) for a in V]
    near = [mask(lambda a: (a & b).bit_count() >= 4) for b in V]
    opposite = [mask(lambda a: (a & b).bit_count() <= 1) for b in V]
    pool = sum(1 << i for i in range(len(V)) if not lo[i] & opposite[i])
    ban = [union(hi, b) for b in opposite]
    allowances = (0, 3, 6, 9, 12, 15, 19, 24)
    best = [0] * len(allowances)
    nodes = 0

    def visit(yes, maybe, a, b):
        nonlocal best, nodes
        nodes += 1
        clash = (a & b).bit_count() // 2
        score = [yes.bit_count() - max(0, clash - t) for t in allowances]
        best = list(map(max, best, score))
        if all(s + maybe.bit_count() <= m for s, m in zip(score, best)):
            return
        i = max(indices(maybe),
                key=lambda j: min((lo[j] & maybe).bit_count(),
                                  (hi[j] & maybe).bit_count()))
        extra = lo[i] & maybe
        bad = union(ban, extra)
        if not bad & (yes | extra):
            visit(yes | extra, maybe & ~(extra | bad),
                  a | union(near, extra), b | union(opposite, extra))
        visit(yes, maybe & ~hi[i], a, b)

    visit(0, pool, 0, 0)
    assert best == [26, 26, 26, 27, 27, 28, 30, 31]
    print('boundary', pool.bit_count(), nodes, best)


def profiles(k):
    # A sorted list of ten membership masks. Repeated rows are allowed.
    states = {(0,) * 10}
    for m in range(k):
        tables = [[sum(v for i, v in enumerate(perm) if x >> i & 1)
                   for x in range(2 << m)]
                  for perm in permutations([1 << j for j in range(m + 1)])]
        new = set()
        for state in states:
            def extend(start, left, word):
                if start == 10:
                    assert left == 0
                    new.add(min(tuple(sorted(t[u] for u in word))
                                for t in tables))
                    return
                value = state[start]
                stop = start + state.count(value)
                for count in range(max(0, left - (10 - stop)),
                                   min(left, stop - start) + 1):
                    extend(stop, left - count, word + [value] * (stop - start - count)
                           + [value + (1 << m)] * count)
            extend(0, 4, [])
        states = new
    return states


def check_lifts(k):
    adj = [{j for j, y in enumerate(V) if (x ^ y).bit_count() == 2} for x in V]
    cases = profiles(k)
    exceptions = 0
    for word in sorted(cases):
        graph = [row.copy() for row in adj]
        for j in range(k):
            s = sum(1 << i for i, v in enumerate(word) if v >> j & 1)
            for t in (s, 0):
                clique = {i for i, x in enumerate(V) if x & s == t}
                for i in clique:
                    graph[i] -= clique
        isolated = {i for i, row in enumerate(graph) if not row}
        if isolated:
            exceptions += 1
            assert len(isolated) == 2
            assert {1023 ^ V[i] for i in isolated} == {V[i] for i in isolated}
            assert any(all((V[i] & s) == s for s in
                           (sum(1 << x for x, v in enumerate(word) if v >> j & 1)
                            for j in range(k))) for i in isolated)
        remaining = set(range(len(V))) - isolated
        seen = {min(remaining)}
        remaining -= seen
        while remaining:
            for i in sorted(remaining):
                earlier = graph[i] & seen
                if earlier:
                    frontier = {earlier.pop()}
                    while frontier and earlier:
                        frontier = set().union(*(graph[v] for v in frontier)) & earlier
                        earlier -= frontier
                    if not earlier:
                        seen.add(i)
                        remaining.remove(i)
                        break
            else:
                raise AssertionError(word)
    print('lifts', k, len(cases), exceptions)


if __name__ == '__main__':
    check_boundary()
    check_lifts(5)

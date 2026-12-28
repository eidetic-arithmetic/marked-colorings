"""Nine letters, up to five nonstars and two errors. Requires python-sat."""
from itertools import combinations, combinations_with_replacement
from pysat.solvers import Solver
from pysat.formula import IDPool

GROUND = tuple(range(9))
TRIPLES = list(map(frozenset, combinations(GROUND, 3)))
QUADS = list(map(frozenset, combinations(GROUND, 4)))


def cases(weights):
    # Equal weights permute. Errors of size three ban an extension,
    # errors of size four lower a site's required multiplicity.
    seen = set()
    for a, b in combinations_with_replacement(TRIPLES + QUADS, 2):
        key = min(tuple(sorted((w, i in u, i in v)
                               for i, w in enumerate(weights)))
                  for u, v in ((a, b), (b, a)))
        if key not in seen:
            seen.add(key)
            yield a, b


def check(weights, a, b):
    def excess(e):
        return sum(weights[i] - 1 for i in e)

    colors = range(sum(weights) - 6)
    sites = sorted(QUADS, key=lambda e: (-excess(e), tuple(sorted(e))))
    rows = [r for r in TRIPLES if r not in (a, b)]
    ids = IDPool()
    with Solver(name="cadical195") as solver:
        add = solver.add_clause
        used = {(e, c): ids.id() for e in sites for c in colors}
        extra = {e: ids.id() for e in sites}
        bad = {r: ids.id() for r in rows}

        # Take a lexicographically largest row-major incidence array.
        def lex(x, y):
            prefix = []
            for i, j in zip(x, y):
                if i == j:
                    continue
                add(prefix + [i, -j])
                q = ids.id()
                add(prefix + [-i, -j, q])
                add(prefix + [i, j, q])
                prefix = [-q]

        for i, j in combinations(colors, 2):
            lex([used[e, i] for e in sites], [used[e, j] for e in sites])
        for i, j in combinations(GROUND, 2):
            if weights[i] != weights[j] or any(
                    (i in t) != (j in t) for t in (a, b)):
                continue
            pairs = [e for e in sites if i in e and j not in e]
            lex([used[e, c] for e in pairs for c in colors],
                [used[(e - {i}) | {j}, c] for e in pairs for c in colors])

        for c in colors:
            for i in GROUND:
                add([used[e, c] for e in sites if i not in e])
        for e in sites:
            demand = 1 + excess(e) - (e == a) - (e == b)
            bits = [used[e, c] for c in colors]
            for subset in combinations(bits, len(colors) - demand + 1):
                add(list(subset))
            for subset in combinations(bits, len(colors) - demand):
                add(list(subset) + [-extra[e]])
            for f in sites:
                if min(e) < min(f) and not e & f:
                    for c in colors:
                        add([-used[e, c], -used[f, c]])

        for r in rows:
            opposite = [e for e in sites if not e & r]
            missing = [ids.id() for c in colors]
            for c in colors:
                for e in opposite:
                    add([-missing[c], -used[e, c]])
            unpaid = []
            for i in set(GROUND) - r:
                u = ids.id()
                unpaid.append(u)
                for e in opposite:
                    if i in e:
                        add([-u, extra[e]])
            # A failed row either misses a charge or lacks more
            # than excess(r) residual names on the opposite ground.
            q = ids.id()
            add([-bad[r], q] + unpaid)
            for subset in combinations(missing, len(colors) - excess(r)):
                add(list(subset) + [-q])
        for r, t in combinations(rows, 2):
            if not r & t:
                add([bad[r], bad[t]])
        if solver.solve():
            raise AssertionError((weights, a, b))


if __name__ == "__main__":
    for marks in [(), (2,), (2, 2), (3,)]:
        weights = marks + (1,) * (9 - len(marks))
        for n, (a, b) in enumerate(cases(weights), 1):
            check(weights, a, b)
        print(weights, n, "UNSAT cases", flush=True)

"""Negative-entry cases with two distinct five-cores. See Lower-Negative.md."""

from collections import Counter
from itertools import combinations

from pysat.solvers import Solver

from lower16_split import MARKS, choice, demand, representatives, signs, subsets


def split_traces(code):
    s = signs(code)
    return sorted({choice(p) & choice(p ^ (1 << i))
                   for p in range(32) for i in range(5)
                   if s[p] != s[p ^ (1 << i)]})


def free_obstruction(free):
    """Find a free trace disjoint from both ends of an odd walk of free triples."""
    owner = {d: t for t in free for d in subsets(t, 3)}
    edges = {d: [u for u in owner if not d & u] for d in owner}
    for t in free:
        queue = [d for d in owner if not d & t]
        parity = {d: 1 for d in queue}
        used = {d: {t, owner[d]} for d in queue}
        for d in queue:
            for u in edges[d]:
                if u not in parity:
                    parity[u] = -parity[d]
                    used[u] = used[d] | {owner[u]}
                    queue.append(u)
                elif parity[u] == parity[d]:
                    return used[u] | used[d]
    return None


def check_proof(solver, checker, assumptions):
    """Replay nonempty additions globally, then check the required conflicts."""
    steps = 0
    for line in solver.get_proof():
        if line.startswith("d"):
            continue
        row = list(map(int, line.split()))
        if not row or row.pop() != 0:
            raise ValueError(("proof format", line))
        if not row:
            continue
        if checker.propagate(assumptions=[-x for x in row])[0]:
            raise ValueError(("propagation failed", line))
        steps += 1
        if not checker.add_clause(row, no_return=False):
            return steps
    for clause in assumptions:
        if checker.propagate(assumptions=clause)[0]:
            raise ValueError(("conflict missing", clause))
    return steps


class Weighted:
    """Common eight-color CNF with activations for sets of traces."""

    def __init__(self, traces, active):
        k = 8
        self.activate = {t: i + 1 for i, t in enumerate(traces)}
        self.used = []
        self.solver = Solver(name="g4", with_proof=True)
        self.checker = Solver(name="m22")
        self.count = 0

        def add(row):
            self.count += 1
            self.solver.add_clause(row)
            self.checker.add_clause(row)

        owners = {}
        for t in traces:
            for i in range(1, 5):
                for d in subsets(t, i):
                    for b in subsets(MARKS, 5 - i):
                        owners.setdefault(d | b, set()).add(t)
        sites = sorted(owners, key=lambda p: (-demand(p), p))
        available = [p for p in sites if owners[p] & active]
        fixed = next((p, q) for p in available for q in available
                     if not p & q and demand(p) + demand(q) == 7)
        self.required = [owners[p] for p in fixed]
        order = list(fixed) + [p for p in sites if p not in fixed]

        def start(i):
            return 1 + len(traces) + i * (k + 1)

        for i, p in enumerate(order):
            base = start(i)
            if i < 2:
                off = 0 if not i else demand(order[0])
                for c in range(1, k + 1):
                    name = base + c
                    add([name if off < c <= off + demand(p) else -name])
            else:
                for t in owners[p]:
                    add([-self.activate[t], base])
                for miss in combinations(range(1, k + 1), k + 1 - demand(p)):
                    add([-base] + [base + c for c in miss])
            for j, q in enumerate(order[:i]):
                if p & q:
                    continue
                for c in range(1, k + 1):
                    add([-base - c, -start(j) - c])

    def covers(self, active):
        return all(r & active for r in self.required)

    def exclude(self, active):
        if not self.covers(active):
            raise ValueError("fixed sites not active")
        ass = [self.activate[t] for t in sorted(active)]
        if self.solver.solve(assumptions=ass):
            raise ValueError(("weighted witness failed", sorted(active)))
        self.used.append(ass)

    def finish(self):
        steps = check_proof(self.solver, self.checker, self.used)
        self.solver.delete()
        self.checker.delete()
        return steps


def classify(code):
    traces = split_traces(code)
    stats = Counter()
    if any(sum(not t & (3 << (2*i)) for t in traces) == 16 for i in range(5)):
        stats["cube"] = 1
        return stats
    weighted = []
    solver = Solver(name="g4")
    clauses = []

    def add(row):
        clauses.append(row)
        solver.add_clause(row)

    def var(t, i):
        return 1 + 5 * traces.index(t) + i

    for j, t in enumerate(traces):
        add([var(t, i) for i in range(5)])
        for i, h in combinations(range(5), 2):
            add([-var(t, i), -var(t, h)])
        for i in range(2, 5):
            add([-var(t, i)] + [var(u, i - 1) for u in traces[:j]])
        for u in traces[:j]:
            if (t & u).bit_count() >= 3:
                for i in range(1, 5):
                    add([-var(t, i), var(u, 0), var(u, i)])

    def forbid(active):
        for i in range(1, 5):
            add([var(t, j) for t in sorted(active) for j in range(1, 5) if i != j])

    forbid(traces)  # Lower-Split.md
    while solver.solve():
        model = set(solver.get_model())
        free = [t for t in traces if var(t, 0) in model]
        bad = free_obstruction(free)
        if bad:
            add([-var(t, 0) for t in sorted(bad)])
            stats["walk"] += 1
            continue
        active = max(({t for t in traces if var(t, i) in model} for i in range(1, 5)),
                     key=len) | set(free)
        witness = next((w for w in weighted if w.covers(active)), None)
        if witness is None:
            witness = Weighted(traces, active)
            weighted.append(witness)
            stats["weighted_cnfs"] += 1
            stats["weighted_clauses"] += witness.count
        witness.exclude(active)
        forbid(active)
        stats["weighted_tests"] += 1
    solver.delete()
    for w in weighted:
        stats["weighted_steps"] += w.finish()
    stats["label_clauses"] += len(clauses)
    with Solver(name="g4", with_proof=True, bootstrap_with=clauses) as final:
        if final.solve():
            raise ValueError("label solution")
        with Solver(name="m22", bootstrap_with=clauses) as checker:
            stats["label_steps"] += check_proof(final, checker, [[]])
    return stats


def main():
    total = Counter()
    for i, code in enumerate(representatives()):
        row = classify(code)
        print(i, code, dict(row), flush=True)
        total.update(row)
    print("total", dict(total))


if __name__ == "__main__":
    main()

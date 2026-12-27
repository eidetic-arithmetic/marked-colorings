"""Generate the six-pair clauses in Even-Mixed.md."""
from itertools import combinations


bits = [1 << i for i in range(6)]
full = sum(bits)
names = {}
clauses = set()


def subsets(mask, size):
    return [sum(t) for t in combinations([b for b in bits if b & mask], size)]


def diagonal(x, e):
    name = names.setdefault((x & ~e, e), len(names) + 1)
    return name if x.bit_count() % 2 == 0 else -name


for S in subsets(full, 4):
    for x in range(full + 1):
        if x > (x ^ S):
            continue
        path = names.setdefault((x, S), len(names) + 1)
        for e in subsets(S, 2):
            f = S ^ e
            clauses.add((path, -diagonal(x, e), -diagonal(x ^ e, f)))
            for a in bits:
                if a & f:
                    clauses.add((path, -diagonal(x, e), diagonal(x ^ a, e),
                                 -diagonal(x ^ f, e)))
        for y in (x, x ^ S):
            clauses.add(tuple(sorted((-path, -diagonal(y, full ^ S)))))

assert (len(names), len(clauses)) == (720, 9600)
print("p cnf", len(names), len(clauses))
for clause in sorted(clauses):
    print(*clause, 0)

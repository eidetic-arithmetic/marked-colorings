"""Check the exact certificate chi_f(G + A x B) = 13/2 (standard library only).

Usage: python3 verify_certificate.py certificate_13_2.json
Primal: the listed sets are independent, every vertex is covered with total weight >= 1,
and the weights sum to 13/2, so chi_f <= 13/2.
Dual: y >= 0, every independent set has y-weight <= 1, and sum(y) = 13/2, so chi_f >= 13/2.
Every independent set meets each table (a clique) at most once, and every vertex lies in a
table, so enumerating one-or-no entry per table with pairwise non-adjacency lists them all.
"""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path


def require(condition, message):
    # Certificate checks must still run with python -O or PYTHONOPTIMIZE set.
    if not condition:
        raise ValueError(message)


def verify_certificate(d):
    n = d["n"]
    require(type(n) is int and n >= 0, "n must be a nonnegative integer")
    adj = [set() for _ in range(n)]
    require(isinstance(d["edges"], list), "edges must be a list")
    for edge in d["edges"]:
        require(isinstance(edge, list) and len(edge) == 2,
                "every edge must have two endpoints")
        u, v = edge
        require(all(type(w) is int and 0 <= w < n for w in edge),
                "invalid edge endpoint")
        require(u != v, "self-loops are not allowed in a simple graph")
        adj[u].add(v)
        adj[v].add(u)

    tables = d["tables"]
    require(isinstance(tables, list) and all(isinstance(t, list) for t in tables),
            "tables must be lists of vertices")
    require(all(type(v) is int and 0 <= v < n for t in tables for v in t),
            "invalid table vertex")
    require(sorted(v for t in tables for v in t) == list(range(n)),
            "tables must partition the vertices")
    for t in tables:
        require(all(v in adj[u] for u in t for v in t if u != v),
                "tables must be cliques")

    cov = [F(0)] * n
    total = F(0)
    for c in d["primal"]:
        vertices, weight = c["set"], F(c["weight"])
        require(isinstance(vertices, list), "primal set must be a list of vertices")
        require(all(type(v) is int and 0 <= v < n for v in vertices),
                "invalid primal vertex")
        require(len(vertices) == len(set(vertices)), "repeated vertex in a primal set")
        require(weight >= 0, "negative primal weight")
        require(all(v not in adj[u] for u in vertices for v in vertices if u != v),
                "primal set not independent")
        for v in vertices:
            cov[v] += weight
        total += weight
    require(all(x >= 1 for x in cov), "primal does not cover every vertex")

    y = [F(t) for t in d["dual"]]
    require(len(y) == n, "dual must have one weight per vertex")
    require(all(t >= 0 for t in y), "negative dual weight")
    worst = F(0)

    def rec(i, load, blocked):
        nonlocal worst
        if i == len(tables):
            worst = max(worst, load)
            return
        rec(i + 1, load, blocked)
        for v in tables[i]:
            if v not in blocked:
                rec(i + 1, load + y[v], blocked | adj[v])

    rec(0, F(0), frozenset())
    require(worst <= 1, "dual violated by an independent set")
    dual_total = sum(y, F(0))
    require(total == dual_total == F(13, 2),
            "primal and dual weights must both equal 13/2")
    return total, dual_total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("certificate", type=Path)
    args = parser.parse_args()
    try:
        with args.certificate.open(encoding="utf-8") as source:
            total, dual_total = verify_certificate(json.load(source))
    except (KeyError, TypeError, ValueError, ZeroDivisionError, OSError) as error:
        parser.exit(1, f"invalid certificate: {error}\n")
    print("certified: chi_f = 13/2 (primal weight", total,
          ", dual weight", dual_total, ")")


if __name__ == "__main__":
    main()

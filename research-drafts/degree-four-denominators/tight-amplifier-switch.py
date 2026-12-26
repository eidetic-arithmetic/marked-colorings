"""Local checks for tight-amplifier-switch.md. Run with python3 -B."""
from itertools import combinations, product

import networkx as nx


def require(test):
    if not test:
        raise AssertionError("failed switch check")


def reset():
    mandatory = "AY AV YV VH VL HL YW BW HC HD WC WD".split()
    for row, spare, x, t, switch in [
        ("0 0 0 0 1 2 1 0 2", 0, 0, 0, True),
        ("0 0 0 3 1 2 1 0 2", 1, 0, 1, True),
        ("01 01 01 35 23 45 26 01 46", 1, 0, 2, True),
        ("0 1 1 2 1 2 0 1 0", 0, 1, 1, False),
    ]:
        labels = {v: set(map(int, names))
                  for v, names in zip("ABCDYVHLW", row.split())}
        s = len(labels["A"])
        require(all(len(lst) == s and lst <= set(range(3*s + spare))
                    for lst in labels.values()))
        require(len(labels["A"] - labels["B"]) == x)
        require(len(labels["C"] - labels["D"]) == t)
        require(all(not labels[u] & labels[v] for u, v in mandatory))
        if switch:
            require(not labels["Y"] & labels["L"])
    g = nx.Graph(tuple(e) for e in mandatory)
    g.add_edge("A", "B")
    require(nx.is_biconnected(g))
    g.add_edge("Y", "L")
    g.add_edge("C", "D")
    require(nx.check_planarity(g)[0])
    require(all(g.degree[v] <= (3 if v in "ABCD" else 4) for v in g))
    order = "ABVWYLHCD"
    require(set(g) == set(order))
    for i, _ in enumerate(order):
        live = [v for v in order[:i] if v in "CD" or set(g[v]) & set(order[i:])]
        require(len(live) <= 3)


def intervals():
    def reset_values(qs):
        return {2} | {q + 2 for q in qs}

    additions = {1}
    for _ in range(7):
        additions = reset_values(additions)
    additions = {t + u for t in additions for u in reset_values({1})}
    require(additions == set(range(4, 19)))
    qs = {6}
    for h in range(1, 11):
        qs = reset_values({2*q + 3 for q in qs})
        qs = {q + t for q in qs for t in additions}
        require(qs == set(range(6, 29*2**h - 22)))


def contacts():
    # Exhaust all lists for the three outside contacts at small folds.
    # Enumerate feasible assignments of lists at a, b and u directly.
    for s, spare in [(1, 0), (1, 1), (2, 0), (2, 1)]:
        lists = [frozenset(c) for c in combinations(range(3*s+spare), s)]
        outside = {p: [q for q in lists if not p & q] for p in lists}
        # By symmetry fix the first contact.
        p = lists[0]
        for q, t in product(lists, repeat=2):
            extends = any(not a & b and not a & u and not b & u
                          for a, b, u in product(outside[p], outside[q], outside[t]))
            require(extends == (len(p & q & t) <= spare))


def recolor():
    # For a deleted edge pr or yp, allow an arbitrary forbidden outside
    # color at each of the three diamond vertices other than x.
    for missing in ("pr", "yp"):
        edges = set("xp xr yp yr pr".split()) - {missing}
        for avoid in product(range(3), repeat=3):
            def valid(word):
                c = dict(zip("xypr", word))
                return (c["x"] != c["y"] and
                        all(c[u] != c[v] for u, v in edges) and
                        all(c[u] != a for u, a in zip("ypr", avoid)))
            require(any(valid(word) for word in product(range(3), repeat=4)))


if __name__ == "__main__":
    reset()
    intervals()
    contacts()
    recolor()
    print("Reset, ten interval stages, three-contact test and recolorings passed.")

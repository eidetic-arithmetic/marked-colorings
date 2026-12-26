"""Finite checks for tight-amplifier.md. Run with python3 -B tight-amplifier.py."""
from itertools import combinations

import networkx as nx


def graph(edges):
    g = nx.Graph()
    g.add_edges_from(tuple(edge) for edge in edges.split())
    return g


DOUBLE = graph("BX BY CX CY XY AU AV DU DV UY VX")
UNIT = graph("BC BV CV AD VD")
DIAMOND = graph("CX CY DX DY XY")


def require(test):
    if not test:
        raise AssertionError("failed amplifier check")


def check_list(labels, s, spare, x, t):
    require(set(labels) == set(DOUBLE))
    require(all(len(value) == s and value <= set(range(3*s + spare))
                for value in labels.values()))
    require(all(not labels[u] & labels[v] for u, v in DOUBLE.edges()))
    require(len(labels['A'] - labels['B']) == x)
    require(len(labels['C'] - labels['D']) == t)


def table():
    for row in ("0 0 0 0 1 2 1 2", "0 1 1 0 0 2 1 2",
                "01 02 02 13 14 35 24 25"):
        labels = {v: set(map(int, digits))
                  for v, digits in zip("ABCDXYUV", row.split())}
        s = len(labels['A'])
        same = labels['A'] == labels['B']
        check_list(labels, s, 0, 0 if same else 1, 0 if same else s)
    for m in range(1, 4):
        labels = {v: set(range(i*m, (i+1)*m)) for i, v in enumerate("BXY")}
        labels['A'] = labels['B']
        for i, (u, v) in enumerate(zip("BXY", "CUV")):
            labels[v] = labels[u] - {i*m} | {3*m}
        for names in combinations((0, m, 2*m), m):
            labels['D'] = set(names)
            check_list(labels, m, 1, 0, m)


def geometry(g, order, bags, tree_edges):
    h = g.copy()
    h.add_edges_from([("A", "B"), ("C", "D")])
    require(nx.check_planarity(h)[0])
    require(nx.is_biconnected(nx.compose(g, graph("AB"))))
    require(all(g.degree[v] <= (2 if v in "ABCD" else 4) for v in g))
    require(set(order) == set(h) and len(order) == len(h))
    for i, _ in enumerate(order):
        live = [v for v in order[:i]
                if v in "CD" or set(h[v]).intersection(order[i:])]
        require(len(live) <= 4)
    tree = nx.Graph()
    tree.add_nodes_from(range(len(bags)))
    tree.add_edges_from(tree_edges)
    require(nx.is_tree(tree) and max(map(len, bags)) <= 4)
    for u, v in h.edges():
        require(any(u in bag and v in bag for bag in bags))
    for v in h:
        require(nx.is_connected(tree.subgraph(
            [i for i, bag in enumerate(bags) if v in bag])))


def build(q):
    bits = bin(q + 3)[2:]
    head = int(bits[:3], 2)
    g = DIAMOND if head < 6 else nx.contracted_nodes(
        DOUBLE, "A", "B", self_loops=False)
    g = nx.convert_node_labels_to_integers(g, label_attribute="letter")
    marks = tuple(next(v for v in g if g.nodes[v]["letter"] == x) for x in "CD")
    allowance = 1 if head < 6 else 3
    steps = ([UNIT] if head % 2 else [])
    for bit in bits[3:]:
        steps.append(DOUBLE)
        if bit == "1":
            steps.append(UNIT)
    for step in steps:
        names = dict(zip("AB", marks))
        others = [v for v in step if v not in names]
        names.update({v: len(g)+i for i, v in enumerate(others)})
        g.add_edges_from((names[u], names[v]) for u, v in step.edges())
        marks = names["C"], names["D"]
        allowance = 2*allowance+3 if step is DOUBLE else allowance+1
    require(allowance == q)
    require(len(g) == 6*(len(bits)-1) - 11 + 3*bits.count("1"))
    require(all(g.degree[v] == 2 for v in marks) and not g.has_edge(*marks))
    require(nx.is_biconnected(g))
    g.add_edge(*marks)
    require(max(dict(g.degree).values()) <= 4 and nx.check_planarity(g)[0])


if __name__ == "__main__":
    table()
    geometry(DOUBLE, "ABXYCUVD", ["ADXY", "ABXY", "CDXY", "ADYU", "ADXV"],
             [(0, i) for i in range(1, 5)])
    geometry(UNIT, "ABCDV", ["ABCD", "BCDV"], [(0, 1)])
    for denominator in list(range(1, 129)) + [256, 2026, 10**6, 2**32-4]:
        build(denominator)
    print("Six color blocks, local decompositions and 132 denominator graphs passed.")

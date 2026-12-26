"""Verify the first tight fold and the edge switch in sharp-denominator.tex."""

from dataclasses import dataclass
from itertools import combinations


Interval = tuple[int, int]
Palette = list[Interval]
Edge = tuple[str, str]


def size(palette: Palette) -> int:
    return sum(end - start for start, end in palette)


def intersection(left: Palette, right: Palette) -> Palette:
    """Intersect two sorted lists of disjoint half-open token intervals."""
    result = []
    i = j = 0
    while i < len(left) and j < len(right):
        left_start, left_end = left[i]
        right_start, right_end = right[j]
        if left_start < right_end and right_start < left_end:
            result.append((max(left_start, right_start), min(left_end, right_end)))
        if left_end <= right_end:
            i += 1
        if right_end <= left_end:
            j += 1
    return result


def partition(palette: Palette, sizes: list[int]) -> list[Palette]:
    """Split a palette into consecutive portions of the prescribed sizes."""
    assert all(length >= 0 for length in sizes)
    assert sum(sizes) == size(palette)
    pieces = []
    index = 0
    start = palette[0][0] if palette else 0
    for length in sizes:
        piece = []
        while length:
            end = min(start + length, palette[index][1])
            piece.append((start, end))
            length -= end - start
            start = end
            if start == palette[index][1]:
                index += 1
                if index < len(palette):
                    start = palette[index][0]
        pieces.append(piece)
    return pieces


def edge(u: str, v: str) -> Edge:
    return (u, v) if u < v else (v, u)


@dataclass
class Product:
    vertices: list[str]
    clocks: set[str]
    selectors: set[str]


def check_coloring(vertices: set[str], edges: set[Edge], color: dict[str, Palette],
                   fold: int, width: int) -> None:
    assert set(color) == vertices
    for vertex, palette in color.items():
        assert size(palette) == fold, vertex
        assert all(0 <= start < end <= width for start, end in palette), vertex
        adjacent = zip(palette, palette[1:])
        assert all(end <= start for (_, end), (start, _) in adjacent), vertex
    for u, v in edges:
        assert not intersection(color[u], color[v]), (u, v)


def check(q: int, s: int) -> tuple[int, int, int]:
    assert q >= 2 and (q & (q - 1)) == 0 and 1 <= s <= q
    r = 4 * q - 1
    K = 16 * q
    Q = 2 * q ** (1 + s * (r - 1))
    a = Q // (2 * q)
    x_labels = [f"X{i}" for i in range(r - 1)]
    y_labels = [f"Y{i}" for i in range(r)]
    selectors = [
        {label: f"{label}/{parity}" for label in x_labels + ["U", "V"] + y_labels + ["D"]}
        for parity in range(2)
    ]
    all_selectors = set(selectors[0].values()) | set(selectors[1].values())
    clocks = [f"clock/{i}" for i in range(K)]
    all_clocks = set(clocks)
    groups = [clocks[4 * j:4 * j + 4] for j in range(s + 1)]
    triple_start = 4 * (s + 1)
    triples = [clocks[triple_start + 3 * i:triple_start + 3 * i + 3] for i in range(2)]
    idle = clocks[triple_start + 6:]
    rows = [
        [i for i in range(r) if ((i + 1) & vector).bit_count() % 2 == 0]
        for vector in range(1, r + 1)
    ]

    # Construct every edge of G, then record the veto edge of G+.
    assert len(all_selectors) == len(all_clocks) == K
    vertices = all_clocks | all_selectors
    edges = {edge(u, v) for part in (all_clocks, all_selectors) for u, v in combinations(part, 2)}
    products: list[Product] = []
    circles: list[list[str]] = []

    def add_product(name, count, allowed_clocks, allowed_selectors):
        product = Product([f"{name}/{i}" for i in range(count)],
                          set(allowed_clocks), set(allowed_selectors))
        vertices.update(product.vertices)
        edges.update(edge(u, v) for u, v in combinations(product.vertices, 2))
        forbidden = (all_clocks - product.clocks) | (all_selectors - product.selectors)
        edges.update(edge(u, v) for u in product.vertices for v in forbidden)
        products.append(product)

    for parity, selector in enumerate(selectors):
        names = set(selector.values())
        parity_groups = groups[parity::2]
        allowed_d = set(triples[parity]).union(*parity_groups)
        edges.update(edge(clock, selector["D"]) for clock in all_clocks - allowed_d)
        for group in groups[1 - parity::2]:
            edges.update(edge(clock, label) for clock in group for label in names)

        p = 2 * q + len(parity_groups)
        circle = [f"circle/{parity}/{i}" for i in range(p)]
        circles.append(circle)
        vertices.update(circle)
        for i, j in combinations(range(p), 2):
            if min(j - i, p - (j - i)) >= q:
                edges.add(edge(circle[i], circle[j]))
        forbidden = (all_clocks - set(triples[parity])) | {selector["D"]}
        edges.update(edge(u, v) for u in circle for v in forbidden)

    edges.update(edge(clock, selectors[s % 2]["U"]) for clock in groups[s])
    edges.update(edge(clock, selectors[0]["V"]) for clock in groups[0][1:])
    veto = edge(groups[0][0], selectors[0]["V"])
    assert veto not in edges

    for j, group in enumerate(groups):
        selector = selectors[j % 2]
        if j == 0:
            x_parts = [["U", "V"]] + [[label] for label in x_labels]
            z_parts = x_parts
        else:
            x_parts = [[label] for label in x_labels] + [["U", "V"]]
            z_parts = [[label] for label in x_labels[1:]] + [["U"], ["X0", "V"]]
        for i, row in enumerate(rows):
            first = [y_labels[i]] + [label for k in row for label in x_parts[k]]
            second = z_parts[i] + [y_labels[k] for k in row]
            add_product(f"Hx+y/{j}/{i}", 1, group, [selector[label] for label in first])
            add_product(f"Hy+z/{j}/{i}", 1, group, [selector[label] for label in second])

    for j in range(s):
        current, following = selectors[j % 2], selectors[(j + 1) % 2]
        allowed = (set(current.values()) - {current["U"]}) | {following["X0"]}
        add_product(f"transfer/{j}/first", 4, groups[j] + groups[j + 1], allowed)
        add_product(f"transfer/{j}/second", 4, groups[j] + groups[j + 1], all_selectors - allowed)

    # Realize the intersection masses using integer intervals of clock tokens.
    color = {clock: [(i * Q, (i + 1) * Q)] for i, clock in enumerate(clocks)}
    color.update({label: [] for label in all_selectors})
    for j, group in enumerate(groups):
        if j == 0:
            x = [a] * r
            v = 1
            u = a - v
        else:
            t = a // q ** ((s - j + 1) * (r - 1))
            x = [a - q ** i * t for i in range(r - 1)]
            x.append(r * a - sum(x))
            u = a - q ** (r - 1) * t
            v = x[-1] - u
        y = [Q - sum(x[k] for k in row) for row in rows]
        ordinary_x = x[1:] if j == 0 else x[:-1]
        masses = [v, u] + ordinary_x + y + [Q // q]
        labels = ["V", "U"] + x_labels + y_labels + ["D"]
        selector = selectors[j % 2]
        available = [interval for clock in group for interval in color[clock]]
        for label, palette in zip(labels, partition(available, masses)):
            color[selector[label]].extend(palette)

    unassigned = []
    for parity, (triple, circle) in enumerate(zip(triples, circles)):
        d = selectors[parity]["D"]
        remaining_d = Q - size(color[d])
        available = [interval for clock in triple for interval in color[clock]]
        d_piece, circle_area = partition(available, [remaining_d, len(circle) * (Q // q)])
        color[d].extend(d_piece)
        unassigned.extend(circle_area)
        portions = partition(circle_area, [Q // q] * len(circle))
        for vertex in circle:
            color[vertex] = []
        for i, portion in enumerate(portions):
            for offset in range(q):
                color[circle[(i + offset) % len(circle)]].extend(portion)

    unassigned.extend(interval for clock in idle for interval in color[clock])
    ordinary_selectors = sorted(all_selectors - {selector["D"] for selector in selectors})
    remaining = [Q - size(color[label]) for label in ordinary_selectors]
    for label, palette in zip(ordinary_selectors, partition(unassigned, remaining)):
        color[label].extend(palette)

    for product in products:
        clock_area = sorted(interval for clock in product.clocks for interval in color[clock])
        selector_area = sorted(interval for label in product.selectors for interval in color[label])
        available = intersection(clock_area, selector_area)
        color.update(zip(product.vertices, partition(available, [Q] * len(product.vertices))))

    assert len(vertices) == (8 * q + 7) * s + 44 * q - 1
    check_coloring(vertices, edges, color, Q, K * Q)
    shared = intersection(color[veto[0]], color[veto[1]])
    assert size(shared) == 1

    # Replace that token on the clock endpoint with one new token.
    (token, token_end), = shared
    clock = groups[0][0]
    updated = []
    for start, end in color[clock]:
        if not start <= token < end:
            updated.append((start, end))
            continue
        if start < token:
            updated.append((start, token))
        if token_end < end:
            updated.append((token_end, end))
    color[clock] = updated + [(K * Q, K * Q + 1)]
    edges.add(veto)
    check_coloring(vertices, edges, color, Q, K * Q + 1)
    return len(vertices), len(edges), Q


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    for q in (2, 4, 8):
        for s in sorted({1, q // 2, q}):
            n, m, Q = check(q, s)
            print(f"q={q}, s={s}: {n} vertices, {m} edges after switch, fold {Q} verified")

from itertools import combinations


class Components:
    def __init__(self, count):
        self.parent = list(range(count))

    def root(self, vertex):
        while self.parent[vertex] != vertex:
            self.parent[vertex] = self.parent[self.parent[vertex]]
            vertex = self.parent[vertex]
        return vertex

    def merge(self, left, right):
        self.parent[self.root(left)] = self.root(right)


def median(tree, samples):
    threshold = len(samples) // 2
    for candidate, neighbors in enumerate(tree):
        heavy = False
        for first in neighbors:
            branch = {first}
            queue = [(first, candidate)]
            while queue:
                vertex, parent = queue.pop()
                for neighbor in tree[vertex]:
                    if neighbor != parent:
                        branch.add(neighbor)
                        queue.append((neighbor, vertex))
            if sum(sample in branch for sample in samples) > threshold:
                heavy = True
                break
        if not heavy:
            return candidate
    raise AssertionError('missing median')


def topology(vertex_count, edges, triangles, palettes, q, samples):
    lower = Components(vertex_count)
    upper = Components(len(edges))
    varying = [palettes[left] != palettes[right] for left, right in edges]
    for index, (left, right) in enumerate(edges):
        if not varying[index]:
            lower.merge(left, right)
    for triangle in triangles:
        changing = [edge for edge in triangle if varying[edge]]
        for edge in changing[1:]:
            upper.merge(changing[0], edge)
    node_id = {}
    node_palette = []
    tree = []

    def get_node(key, palette):
        if key not in node_id:
            node_id[key] = len(tree)
            node_palette.append(palette)
            tree.append(set())
        node = node_id[key]
        assert node_palette[node] == palette
        return node

    lower_node = [get_node(('vertex', lower.root(i)), palette) for i, palette in enumerate(palettes)]
    for index, (left, right) in enumerate(edges):
        if varying[index]:
            above = get_node(('edge', upper.root(index)), palettes[left] | palettes[right])
            for endpoint in (left, right):
                below = lower_node[endpoint]
                tree[above].add(below)
                tree[below].add(above)
    visited = {0}
    queue = [0]
    while queue:
        for neighbor in tree[queue.pop()]:
            if neighbor not in visited:
                visited.add(neighbor)
                queue.append(neighbor)
    assert len(visited) == len(tree)
    assert sum(map(len, tree)) == 2 * (len(tree) - 1)
    upper_medians = 0
    for sample in samples:
        m = median(tree, [lower_node[i] for i in sample])
        upper_medians += node_palette[m].bit_count() > palettes[0].bit_count()
        selected = 0
        for color in range(q):
            mask = 1 << color
            binary = Components(vertex_count)
            signs = [bool(palette & mask) for palette in palettes]
            for left, right in edges:
                if signs[left] == signs[right]:
                    binary.merge(left, right)
            node_id = {}
            binary_tree = []
            binary_signs = []
            vertex_nodes = []
            for vertex, sign in enumerate(signs):
                root = binary.root(vertex)
                if root not in node_id:
                    node_id[root] = len(binary_tree)
                    binary_tree.append(set())
                    binary_signs.append(sign)
                vertex_nodes.append(node_id[root])
            for left, right in edges:
                left_node, right_node = vertex_nodes[left], vertex_nodes[right]
                if left_node != right_node:
                    binary_tree[left_node].add(right_node)
                    binary_tree[right_node].add(left_node)
            assert sum(map(len, binary_tree)) == 2 * (len(binary_tree) - 1)
            binary_median = median(binary_tree, [vertex_nodes[i] for i in sample])
            if binary_signs[binary_median]:
                selected |= mask
        assert selected == node_palette[m]
    return upper_medians


def replay(n, r, d, q):
    vertices = [sum(1 << i for i in word) for word in combinations(range(n), r)]
    vertex_id = {vertex: index for index, vertex in enumerate(vertices)}
    palettes = [sum(1 << i for i in word) for word in combinations(range(q), d)]
    vertex_count = len(vertices)
    edges = [(i, j) for i, j in combinations(range(vertex_count), 2)
             if (vertices[i] ^ vertices[j]).bit_count() == 2]
    edge_id = {edge: index for index, edge in enumerate(edges)}
    triangles = []
    previous_edges = [[] for _ in vertices]
    previous_triangles = [[] for _ in vertices]
    for i, j in edges:
        previous_edges[j].append(i)
    for i, j, k in combinations(range(vertex_count), 3):
        pairs = ((i, j), (i, k), (j, k))
        if all(pair in edge_id for pair in pairs):
            triangles.append(tuple(edge_id[pair] for pair in pairs))
            previous_triangles[k].append((i, j))
    if n % 2:
        samples = [[vertex_id[sum(1 << order[(first + step) % n] for step in range(r))]
                    for first in range(n)]
                   for order in (list(range(n)), sorted(range(n), key=lambda j: (j % 2, j)))]
    else:
        samples = [[0, vertex_count // 2, vertex_count - 1]]
    chosen = [palettes[0]]
    checked, upper_medians = 0, 0

    def search():
        nonlocal checked, upper_medians
        index = len(chosen)
        if index == vertex_count:
            checked += 1
            upper_medians += topology(vertex_count, edges, triangles, chosen, q, samples)
            return
        for palette in palettes:
            if any((palette | chosen[left]).bit_count() > d + 1 for left in previous_edges[index]):
                continue
            if any((palette | chosen[left] | chosen[right]).bit_count() > d + 1
                   for left, right in previous_triangles[index]):
                continue
            chosen.append(palette)
            search()
            chosen.pop()

    search()
    print(n, r, d, q, checked, upper_medians, flush=True)


for specification in [(4, 2, 2, 4), (5, 2, 1, 3), (5, 2, 2, 4), (5, 3, 2, 4)]:
    replay(*specification)

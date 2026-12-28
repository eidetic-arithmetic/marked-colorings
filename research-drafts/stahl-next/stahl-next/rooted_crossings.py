"""Integer checks of rooted exchanges, paired cuts, and all displayed row conflicts."""

from collections import Counter, deque
from functools import lru_cache
from itertools import combinations

from projective_cube_dd import rank_profile


def bits(x):
    while x:
        y = x & -x
        yield y
        x ^= y


def ordinary_flow(root, full, pairs):
    """An arc per orientation, with both directed capacities equal to pair weight."""
    cap = Counter()
    for (high, low), w in pairs.items():
        cap[high, low] += w
        cap[full ^ low, full ^ high] += w
    verts = {root, full ^ root} | {v for edge in cap for v in edge}
    large = 1 + sum(cap.values())
    for x in verts:
        for y in verts:
            if x != y and x & y == x:
                cap[x, y] = large
    adj = {x: set() for x in verts}
    for x, y in cap:
        adj[x].add(y)
        adj[y].add(x)
    val = 0
    target = full ^ root
    while True:
        parent = {root: None}
        queue = deque([root])
        while queue and target not in parent:
            x = queue.popleft()
            for y in adj[x]:
                if y not in parent and cap[x, y] > 0:
                    parent[y] = x
                    queue.append(y)
        if target not in parent:
            return val
        add = large
        y = target
        path = []
        while y != root:
            x = parent[y]
            path.append((x, y))
            add = min(add, cap[x, y])
            y = x
        for x, y in path:
            cap[x, y] -= add
            cap[y, x] += add
        val += add


def independence(rows, conflicts, facet=False):
    keys = list(rows)
    n = len(keys)
    adj = [sum(1 << j for j, y in enumerate(keys) if not x & y) for x in keys]
    assert sum(m.bit_count() for m in adj) == 2 * len(conflicts)

    @lru_cache(None)
    def alpha(mask):
        if not mask:
            return 0
        x = mask & -mask
        i = x.bit_length() - 1
        return max(alpha(mask ^ x), rows[keys[i]] + alpha(mask & ~(x | adj[i])))

    def optimal(mask, taken):
        if not mask:
            yield tuple(taken >> i & 1 for i in range(n))
            return
        x = mask & -mask
        i = x.bit_length() - 1
        if alpha(mask ^ x) == alpha(mask):
            yield from optimal(mask ^ x, taken)
        rest = mask & ~(x | adj[i])
        if rows[keys[i]] + alpha(rest) == alpha(mask):
            yield from optimal(rest, taken | x)

    all_rows = (1 << n) - 1
    if facet:
        assert len(rank_profile(optimal(all_rows, 0))[0]) == n
    return alpha(all_rows)


def check(root, full, arms, den, terminal_edges, mode, small=False):
    k = root.bit_count()
    terminals = [arm[-1] for arm in arms]
    assert terminal_edges == {
        (i, j)
        for i, j in combinations(range(len(arms)), 2)
        if not terminals[i] & terminals[j]
    }
    assert all(sum(not (B & x) for B in terminals) == den for x in bits(root))
    pairs = Counter()
    rows = Counter({root: den})
    expected = {tuple(sorted((terminals[i], terminals[j]))) for i, j in terminal_edges}
    for arm in arms:
        A = root
        for B in arm:
            assert B.bit_count() == k and (A ^ B).bit_count() == 2
            assert (A & ~B) & root and not (B & ~A) & root
            H = A | B
            pairs[H, B] += 1
            O = full ^ H
            rows[B] += 1
            rows[O] += 1
            expected.add(tuple(sorted((A, O))))
            expected.add(tuple(sorted((B, O))))
            A = B
    assert sum(rows.values()) == (2 * k + 1) * den
    assert all(sum(w for m, w in rows.items() if m & x) == den * k for x in bits(full))
    conflicts = {(x, y) for x, y in combinations(sorted(rows), 2) if not x & y}
    if mode in ("cycle", "blocks"):
        assert len(rows) == 1 + 2 * k * den
        assert conflicts == expected
    if small:
        assert independence(rows, conflicts, mode == "cycle") == den * k
    flow = ordinary_flow(root, full, pairs)
    assert flow == len(arms)
    print(
        mode,
        "k",
        k,
        "h",
        full.bit_count() - 2 * k,
        "defect",
        den,
        "support",
        len(rows),
        "directed flow",
        flow,
    )


def arm(root, terminal, first, last, arrival):
    remove = root & ~terminal
    add = terminal & ~root
    assert first & remove and last & remove and first != last and arrival & add
    path = []
    for x, y in zip(
        [first, *bits(remove ^ first ^ last), last],
        [arrival, *bits(add ^ arrival)],
        strict=True,
    ):
        root ^= x | y
        path.append(root)
    assert root == terminal
    return path


def cycle(l, even=False, width=0, pad=0, small=False):
    s = 2 * l + 1
    x = [1 << i for i in range(s)]
    y = [1 << (i + s) for i in range(s)]
    root = sum(x)
    blocks = [a | b for a, b in zip(x, y)]
    if width:
        left = l * width - s
        extra = 2 * s
        for i in range(s):
            for _ in range(width - 2):
                blocks[i] |= 1 << extra
                if left > 0:
                    root |= 1 << extra
                    left -= 1
                extra += 1
        assert left == 0
        n = width * s
    else:
        n = 2 * s + 3
        if even:
            root |= 1 << (n + 1)
            blocks[0] |= 1 << (n + 1)
            n += 2
    assert n - 2 * root.bit_count() == (width or 3)
    arms = []
    for j in range(s):
        E = {(j + 2 * r) % s for r in range(l)}
        terminal = sum(blocks[i] for i in E)
        if not width and not even:
            terminal |= 1 << (2 * s + (j % 2 if j < s - 1 else 2))
        if even:
            if j == 0:
                mask = 0b0100
            elif j == 1:
                mask = 0b0011
            elif j == s - 1:
                mask = 0b1010
            elif j % 2:
                mask = 0b0001
            else:
                mask = 0b1100
            assert mask.bit_count() == 1 + (0 not in E)
            terminal |= mask << (2 * s)
        arms.append(arm(root, terminal, x[(j - 1) % s], x[(j + 1) % s], y[j]))
    rim = {(j, j + 1) for j in range(s - 1)} | {(0, s - 1)}
    exterior_counts = {
        sum(bool(z & path[-1]) for path in arms)
        for z in bits(((1 << (n + pad)) - 1) ^ root)
    }
    assert max(exterior_counts) == l
    assert (len(exterior_counts) == 1) == (
        pad == 0 and (bool(width) or (l == 2 and even))
    )
    check(
        root,
        (1 << (n + pad)) - 1,
        arms,
        l + 1,
        rim,
        "blocks" if width else "cycle",
        small,
    )


def complete(t):
    root = (1 << (2 * t)) - 1
    n = 2 * t * t
    arms = []
    for i in range(t):
        A = root
        steps = []
        for j in range(2 * t):
            if j % t == i:
                continue
            a = 2 * t + (2 * t - 2) * i + len(steps)
            A ^= (1 << a) | (1 << j)
            steps.append(A)
        arms.append(steps)
    check(
        root,
        (1 << n) - 1,
        arms,
        t - 1,
        set(combinations(range(t), 2)),
        "complete",
        t == 3,
    )


if __name__ == "__main__":
    for l in range(2, 7):
        for even in (False, True):
            cycle(l, even, small=l == 2)
    cycle(3, pad=5)
    for h in (3, 4, 6):
        for l in (2, 3, 4):
            cycle(l, width=h)
    for t in range(3, 10):
        complete(t)

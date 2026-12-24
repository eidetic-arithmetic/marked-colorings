"""Cycle extension over a three-edge linear forest. See four.md."""
from itertools import combinations

def legal(edges, x, y):
    for z in (x, y):
        if sum((z in e for e in edges)) >= 2:
            return False
    seen = {x}
    for _ in edges:
        for u, v in edges:
            if u in seen or v in seen:
                seen.update((u, v))
    return y not in seen

def gen(edges, h):
    n = max((max(e) for e in edges)) + 1
    forms = [s for i in range(1, 5) for s in combinations(range(n), i) if all(((x in s) != (y in s) for x, y in edges))]

    def go(Q, r, idx):
        if len(Q) == h:
            yield Q
            return
        for j in range(idx, len(forms)):
            s = forms[j]
            for a in range(5 - len(s)):
                for old in combinations(range(n, r), a):
                    k = 4 - len(s) - a
                    S = s + old + tuple(range(r, r + k))
                    if S in Q:
                        continue
                    yield from go(Q + [S], r + k, j)
    yield from go([], n, 0)

def ok(E, Q, soft):
    if len(E) + len(Q) + soft <= 6:
        return True
    if soft and len(E) + len(Q) <= 6:
        return True
    if not Q:
        return not soft
    for s in Q:
        if sum(((x in s) != (y in s) for x, y in E)) + len(Q) - 1 + soft <= 5:
            if ok(E, [t for t in Q if t != s], soft):
                return True
        for e in combinations(s, 2):
            if legal(E, *e) and ok(E + [e], [t for t in Q if not set(e) <= set(t)], soft):
                return True
    return False

def verify():
    for E in [[(0, 1), (2, 3), (4, 5)], [(0, 1), (1, 2), (3, 4)], [(0, 1), (1, 2), (2, 3)]]:
        for h in (4, 5):
            for j, Q in enumerate(gen(E, h)):
                if not ok(E, Q, 5 - h):
                    raise AssertionError((E, Q))
            print(E, h, j + 1, flush=True)
if __name__ == '__main__':
    verify()

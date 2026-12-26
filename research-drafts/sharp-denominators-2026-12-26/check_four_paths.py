"""Replay the path choices, the monitors, and the receiver constraints."""

from itertools import permutations

letters = range(3)


def best(y, p, a, extra=(), deleted=()):
    """Maximum and multiplicity on internal sites given both pinned ends."""
    table = {y[0] == a: (0, 1)}
    for j in range(1, len(p)+1):
        nxt = {}
        for prev, (score, count) in table.items():
            for take in (0, 1):
                if take and (prev or j in extra or
                             (p[j-1] == a and j not in deleted)):
                    continue
                total = score+take
                old, ties = nxt.get(take, (-1, 0))
                if total > old:
                    nxt[take] = total, count
                elif total == old:
                    nxt[take] = total, count+ties
        table = nxt
    if y[-1] == a:
        return table[0]
    value = max(score for score, _ in table.values())
    return value, sum(count for score, count in table.values() if score == value)


def check(y, p, monitors, receive=None):
    assert len(y) == len(p)+2
    assert all(x != z for x, z in zip(y, y[1:]))
    assert all(x != z for x, z in zip(y[1:], p))
    for a in letters:
        marked = {j for j, x in monitors.items() if x == a and 1 <= j <= len(p)}
        assert all(y[j] != a for j in marked)
        size = y[1:-1].count(a)
        assert best(y, p, a)[0] == size
        assert best(y, p, a, marked) == (size, 1)
    if receive is not None:
        h, P, M = receive
        assert p[h-1] == P
        assert best(y, p, P, deleted={h})[0] == y[1:-1].count(P)
        assert best(y, p, M, extra={h})[0] < y[1:-1].count(M)


def run(m):
    count = 0
    sites = range(m+2)
    for A, B, C in permutations(letters):
        check([B if j % 2 else C for j in sites], [A]*m, {})
        count += 1
        for j in range(1, m):
            p = [A]*j+[B]*(m-j)
            diff = []
            for parity in (0, 1):
                y = [C if t % 2 == parity else B if t <= j else A for t in sites]
                check(y, p, {j: B} if y[j] == C else {j+1: A})
                diff.append([int(t == B) for t in y[1:-1]])
                count += 1
            assert [a-b for a, b in zip(*diff)] == \
                [(-1)**t if t < j else 0 for t in range(m)]
        for h in range(1, m+1):
            p = [A]*(h-1)+[B]+[A]*(m-h)
            y = [A if j == h else C if (j-h) % 2 else B for j in sites]
            check(y, p, {h-1: B, h+1: B})
            P, M = A, B
            rx = (h, P, M)
            left = [M if (j-h) % 2 == 0 else C for j in range(h+1)]
            right = [P if j % 2 == 0 else C for j in range(m+1-h)]
            check(left+right, [P]*h+[M]*(m-h), {h: C, h+1: C}, rx)
            right = [P if j % 2 == 0 else M for j in range(m+1-h)]
            check(left+right, [P]*h+[C]*(m-h), {h: C}, rx)
            left = [M if (j-h) % 2 == 0 else P for j in range(h+1)]
            right = [C if j % 2 == 0 else P for j in range(m+1-h)]
            check(left+right, [C]*(h-1)+[P]+[M]*(m-h), {h: C, h+1: P}, rx)
            count += 4
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    print(sum(run(m) for m in range(4, 24, 2)), "path assignments")

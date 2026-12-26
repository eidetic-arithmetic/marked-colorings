"""Compressed list regression for the repeated blocks in Theorem 27."""

from itertools import product


def check(q, s, on):
    m, h, B = 4*q-1, 2*q-1, 32*q
    Q = 2*B*q**((m-1)*s) if on else 1
    a = Q//(2*B)
    T = 2*m*a
    assert 2*(2*m+1) <= B and B*2*a == on*Q
    X, Y, U, V = range(m-1), range(m+1, 2*m+1), m-1, m
    rows = 0
    blocks = []
    for j in range(s):
        d = int(on)*q**((m-1)*j)
        x = [a-q**i*d for i in X]
        x.append(m*a-sum(x))
        u = a-q**(m-1)*d
        y = [(h+1)*a-sum(x[l] for l in range(m) if not ((r+1) & (l+1)).bit_count() % 2)
             for r in range(m)]
        used = x[:-1]+[u, x[-1]-u]+y
        assert min(used) >= 0 and max(used) <= 2*a
        assert sum(used) == T
        offset = (j % 2)*(2*m+1)
        blocks.append({offset+i: value for i, value in enumerate(used)})
    assert blocks[-1][((s-1) % 2)*(2*m+1)+U] == 0

    def test(D, bound, lists):
        nonlocal rows
        # Distinct bins on consecutive blocks, never testing two amounts
        # in the same bin. Exterior R and sector one are already handled.
        assert set(D) <= set(lists)
        level = 2*a*len(D)-bound
        assert 0 <= level <= (2*m+2)*a <= Q
        # The sector-zero false switch and the unused bins are disjoint.
        zero = Q-(1-int(on))*Q-(B-len(D))*2*a-sum(lists[i] for i in D)
        assert zero == sum(2*a-lists[i] for i in D)
        available = zero+Q-level
        rows += 1
        return Q-available

    for j, current in enumerate(blocks):
        base = min(current)
        xlabels = [{i} for i in X]+[{U, V}]
        ylabels = [{i} for i in Y]
        zlabels = [{i+1} for i in range(m-2)]+[{U}, {0, V}]
        for (left, right), r in product([(xlabels, ylabels), (ylabels, zlabels)], range(m)):
            D = right[r].copy()
            for l in range(m):
                if not ((r+1) & (l+1)).bit_count() % 2:
                    D.update(left[l])
            assert len(D) in (h+1, h+2)
            assert test({base+i for i in D}, (h+1)*a, current) == 0
        if j:
            prev = blocks[j-1]
            prev_u = min(prev)+U
            assert not prev.keys() & current.keys()
            both = prev | current
            D = (set(prev)-{prev_u}) | {base}
            assert test(D, T, both) == 0
            assert test(set(both)-D, T, both) == 0
    assert test(set(blocks[0])-{0}, T-a, blocks[0]) == int(on)
    assert rows == 2*m*s+2*(s-1)+1
    return rows


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    examples = list(product((2, 4, 8, 16, 32), (1, 2, 3, 7, 11), (False, True)))
    print(len(examples), "lists,", sum(check(*case) for case in examples),
          "tests including one-symbol deficits at every active last row")

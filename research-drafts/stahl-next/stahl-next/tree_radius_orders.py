"""Winding determinants for Tree-Radius-Orders.md. Integer arithmetic."""

from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import factorial, prod


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum(
        (-1)**j * v * determinant(tuple(r[:j] + r[j+1:] for r in rows[1:]))
        for j, v in enumerate(rows[0]) if v
    )


@lru_cache(None)
def tail_sum(heads):
    k = len(heads)
    columns = range(1, k + 1)
    total = 0
    for tails in product(range(k+1), repeat=k):
        if any(x == y for x, y in zip(tails, heads)):
            continue
        d = determinant(tuple(
            tuple((y == j) - (x == j) for j in columns)
            for x, y in zip(tails, heads)
        ))
        if not d:
            continue
        assert abs(d) == 1
        r = determinant(tuple(
            tuple((y == j) + 2*(k-i)*(x == j) + 2*tails[:i].count(j)
                  for j in columns)
            for i, (x, y) in enumerate(zip(tails, heads))
        ))
        total += d * r * prod(factorial(t) for t in Counter(tails).values())
    return total


def degree(word):
    k = len(word)//2 - 1
    result = 0
    for labels in combinations_with_replacement(range(len(word)), k):
        counts = Counter(labels).values()
        wt = prod(prod(range(1, 2*s, 2)) for s in counts)
        denom = prod(factorial(s) for s in counts)
        v = tail_sum(tuple(word[i] for i in labels))
        assert v % denom == 0
        result += v//denom * wt
    return result


def matchings(m, prefix=()):
    if len(prefix) == 2*m:
        yield prefix
        return
    for x in range(min(m, len(set(prefix))+1)):
        if prefix.count(x) < 2:
            yield from matchings(m, prefix+(x,))


if __name__ == "__main__":
    for word, answer in [
            ("00112233", 784), ("01230123", 688), ("01233210", 688),
            ("0011223344", 62720), ("0123401234", 29120),
            ("0123443210", 29760)]:
        value = degree(tuple(map(int, word)))
        print(word, value, flush=True)
        assert abs(value) == answer
    values = [degree(w) for w in matchings(4)]
    assert len(values) == 105 and abs(sum(values)) == 105*720
    print(len(values), Counter(values), sum(values)//len(values))

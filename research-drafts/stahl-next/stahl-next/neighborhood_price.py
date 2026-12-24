"""Price independent four-sets via triples in antineighborhoods.

Run from stahl-next. See neighborhood-price.md for the numerical interface.
"""
from functools import cache
from math import comb
from four import costs, capacity, forced


@cache
def partitions(n, cap):
    if n == 0:
        return [()]
    return [(j,) + tail for j in range(1, min(n, cap) + 1)
            for tail in partitions(n - j, j)]


@cache
def triple_price(n, p):
    def bill(blocks):
        v, pairs, triples, edges = 0, 0, 0, 0
        for b in blocks:
            triples += pairs * b
            pairs += v * b
            v += b
            edges += comb(b, 2)
        return 12 * triples + p * edges

    return min(map(bill, partitions(n, n)))


def validate(n, p, y, q, a):
    # 48 I_4 >= n a - sum_edges (2 q + p (n - y - t)).
    assert p >= 0 and 2 * q + p * (n - y - 4) >= 0
    for d in range(n):
        assert (triple_price(n - 1 - d, p) + q * d
                - p * d * max(y - d, 0) >= a)


def unmarked():
    n = 18
    p, y, q, a = 97, 4, 500, 4925
    validate(n, p, y, q, a)
    bills = []
    for s in range(6):
        edges, t, extra = (3, 1, 0) if s == 5 else (s, s, costs(n)[s])
        bills.append(48 * extra + edges * (2 * q + p * (n - y - t)))
    bound = (n * a - 11 * max(bills) + 47) // 48
    print("Unmarked bills", bills, "loss at least", bound, "after excluding star replacements")
    assert bound == 31


# A row gives the number of pairs (5 means a triangle), then the
# number of those pairs avoiding the mark.
OPTIONS = [(0, 0), (1, 1), (1, 0), (2, 2), (2, 1), (2, 0), (3, 3),
           (3, 2), (3, 0), (4, 4), (4, 3), (4, 0), (5, 3), (5, 1)]
PRICES = [(76, 3, 445, 3914), (80, 4, 374, 3602), (84, 3, 468, 4152)]


def lower(edges, independent, bonus=0):
    # Edges count repetitions. Each independent four-leaf star
    # improves sum(t-1) by 12. All other edges start at t = 1.
    return max((17 * a - (2 * q + p * (17 - y - 1)) * edges
                + p * (12 * independent + bonus) + 47) // 48
               for p, y, q, a in PRICES)


def marked():
    for line in PRICES:
        validate(17, *line)
    data = []
    for s, a in OPTIONS:
        cap = capacity(18, s)
        unforced = 0 if s == 5 or (s, a) == (4, 3) else costs(18)[s]
        g = (3 if s == 5 else s) - a
        data.append((cap, cap - forced(17, s, a), unforced, a, int(a == 4), g))
    maximum = max(row[0] for row in data)
    threshold = comb(18, 4) + comb(17, 3) - 26
    bounds = {(e, h): lower(e, h) for e in range(49) for h in range(13)}
    checked, survivors = 0, []

    def visit(first, left, size, spare, extra, edges, independent, d, pairs, triples, labels):
        nonlocal checked
        if d > 17 or size + maximum * left < threshold:
            return
        if not left:
            checked += 1
            upper = 26 + min(extra, spare - 2 * comb(17, 3) - triples)
            if bounds[edges, independent] <= upper:
                survivors.append((tuple(OPTIONS[i] for i in labels), upper, edges, independent))
            return
        for i in range(first, len(data)):
            cap, bill, cost, a, h, g = data[i]
            visit(i, left - 1, size + cap, spare + bill, extra + cost, edges + a,
                  independent + h, d + g, pairs + d * g, triples + pairs * g, labels + (i,))

    visit(0, 12, 0, 0, 0, 0, 0, 0, 0, 0, ())
    print("Marked profiles at capacity", checked, "surviving", len(survivors))
    special = ((0, 0),) * 2 + ((4, 4),) * 5 + ((4, 3),) * 3 + ((4, 0),) * 2
    assert checked == 1688255 and survivors == [(special, 351, 29, 5)]
    # The three remaining three-leaf stars gain at least two each.
    value = lower(29, 5, bonus=6)
    print("Last upper bound 351, improved lower bound", value)
    assert value > 351


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    unmarked()
    marked()

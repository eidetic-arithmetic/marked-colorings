"""Structural checks on all oriented lists from twelve_deficits.cpp."""
from mixed_lists import price as price_of
from collections import Counter
import sys

AXES = tuple(range(5))
CENTERS = [frozenset(x for x in range(32) if (g ^ x).bit_count() == 2)
           for g in range(32)]


def switch_extra(words):
    # One old coordinate is always omitted. After the three simultaneous
    # switches, a mixed choice has both signs of the central partner.
    total = 0
    for j in AXES:
        a, b, c, d = sorted(set(AXES)-{j})
        for u, v, w in ((b, c, d), (c, b, d), (d, b, c)):
            sizes = [0]*4
            signs = [0]*4
            for x in words:
                p = ((x >> a) ^ (x >> u)) & 1
                q = ((x >> v) ^ (x >> w)) & 1
                t = 2*p+q
                sizes[t] += 1
                signs[t] |= 1 << (x >> j & 1)
            z = [sizes[i]+sizes[3-i] for i in range(2)]
            total += 2*(min(z)-min(z[i]-(signs[i] == 3)-(signs[3-i] == 3)
                                    for i in range(2)))
    return total


def check(k, price, words):
    mask = set(words)
    score = max(len(mask & layer) for layer in CENTERS)
    if len(words) != k:
        raise ValueError("omission count mismatch")
    if k == 12:
        if score >= 9:
            return "pure-nine"
        # In the all-pure case five varying axes and ten varying products
        # cost at least fifteen single-switch units.
        if not all(any(((x ^ words[0]) & m).bit_count() % 2 for x in mask)
                   for m in range(1, 32) if m.bit_count() in (1, 2)):
            return "pure-constant"
        if price+90 > 156:
            return "pure-price"
        if price+90+switch_extra(words) > 156:
            return "pure-switch"
        return "pure-exception"
    if score < 9:
        return "mixed-low"
    if price <= 78 and not (k == 10 and score == 10 and price == 60):
        return "mixed-cheap"
    return "mixed-layer" if price <= 78 else "mixed-price"


def inspect(row):
    k, price, w, s, *sites = row
    cells = [divmod(x, 64) for x in sites]
    assert all(0 <= i < 6 and not (x >> i & 1) for i, x in cells)
    assert price_of(cells) == (price, w, s)
    oc = Counter(x // 64 for x in sites)
    i, b = oc.most_common(1)[0]
    assert k == b and price == 3*w+s and 10 <= len(sites) <= 12
    if k < 10:
        assert len(sites) == 12 and price > 156
        return "nine"
    words = tuple((x & ((1 << i)-1)) | ((x % 64) >> (i+1) << i)
                  for x in sites if x // 64 == i)
    if len(sites) < 12:
        assert any(layer <= set(words) for layer in CENTERS)
        return "short"
    if price > 156:
        return "expensive"
    return check(k, price, words)


def run(path, count):
    results = Counter()
    with open(path) as lines:
        for line in lines:
            row = list(map(int, line.split()))
            result = inspect(row)
            assert result not in ("pure-constant", "pure-exception", "mixed-low", "mixed-cheap"), row
            results[result] += 1
    print(path, sum(results.values()), sorted(results.items()))
    assert sum(results.values()) == count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    slack, equal = sys.argv[1:]
    run(slack, 27813)
    with open(equal) as rows:
        count = sum(1 for _ in rows)
    assert count > 0
    run(equal, count)

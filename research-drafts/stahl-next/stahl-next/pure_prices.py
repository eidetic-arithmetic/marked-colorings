"""An exact price for nine of the ten sites of a layer. See Fifty-Seven.md."""
from collections import Counter
from pathlib import Path

from low_prices import GROUP, LAYER, OFF, ON, decode, group_orbits, image, survives


def test_prices():
    missing = frozenset({0, 1, 7, 8, 9})
    known = LAYER - {missing}
    group = [g for g in GROUP if image(missing, g) == missing]
    assert len(known) == 9 and len(group) == 24 and known <= ON
    costs = Counter()
    lower = 0
    lines = Path(__file__).with_name('pure_prices.txt').read_text().splitlines()
    for row in lines:
        word, p, *terms = row.split()
        p = int(p)
        assert p >= 0
        points = decode(word)
        assert sorted(points) == list(range(12))
        edges = tuple(zip(points[::2], points[1::2]))
        premium = [0] * 6
        for item in terms:
            i, amount = map(int, item.split('='))
            assert 0 <= i < 6 and amount >= 0
            premium[i] += amount

        here = Counter()
        for s in ON | OFF:
            if survives(s, edges):
                j, = [i for i, e in enumerate(edges) if s.isdisjoint(e)]
                costs[s] += p + premium[j]
                if s in known:
                    here[j] += 1
        h = sum(here.values())
        options = [(13-h)*p]
        options.extend((12-h)*(p+premium[j]) for j in range(6) if here[j] == h)
        lower += min(options)

    def capacity(sites):
        return max(sum(costs[s] for s in part) * (len(group)//len(part))
                   for part in group_orbits(sites, group))

    lower *= len(group)
    on, off = capacity(ON), capacity(OFF)
    margin = lower - 3*on - 44*off
    assert margin > 0
    print("Pure layer:", len(lines), lower, on, off, margin)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    test_prices()

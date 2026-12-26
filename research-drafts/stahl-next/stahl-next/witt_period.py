"""The small Witt design on Z/11Z and its matching profile with a spare point."""

from collections import Counter
from itertools import combinations

BASE = ("01235", "01269", "01278", "01347", "01368", "01579")


def check():
    blocks = [tuple(sorted((int(x) + i) % 11 for x in b))
              for b in BASE for i in range(11)]
    assert len(blocks) == len(set(blocks)) == 66
    for size, multiplicity in ((4, 1), (2, 12)):
        counts = Counter(s for b in blocks for s in combinations(b, size))
        assert counts == Counter({s: multiplicity
                                  for s in combinations(range(11), size)})
    print("66 blocks, every four-set once, every pair twelve times")
    print("retained on every matching:", 66 - 5 * 12 + 10)


if __name__ == "__main__":
    check()

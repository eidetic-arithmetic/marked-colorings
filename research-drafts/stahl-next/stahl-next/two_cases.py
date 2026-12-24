"""Small marked loss inputs. See two-loss.md."""
from math import comb
from pathlib import Path
import sys

from large_eleven import Links, relabel, subsets
from retained_pairs import cap
from three_loss import patterns


def catalog(m, threshold, path):
    """All regular maximal classes above threshold by closing the two triple links."""
    assert threshold > cap(m, 0)
    links = Links(m-2)
    x, y = 1 << (m-2), 1 << (m-1)
    both = [x | y | s for s in subsets(m-2, 2)]
    types = set()
    for a, b in links.closed((threshold-len(both)+1)//2, True):
        if not threshold <= a.bit_count()+b.bit_count()+len(both) <= cap(m, 3):
            continue
        family = both + [x | t for t in links.values(a)] + [y | t for t in links.values(b)]
        types.add(relabel(m, family))
    with path.open('w') as out:
        for sets in sorted(types, key=lambda r: (-len(r), r)):
            print(2, len(sets), *sets, file=out)
    print(m, "points,", len(types), "types of size at least", threshold)


def generate(folder):
    for m in range(9, 14):
        count = 0
        with (folder / f"cases{m}").open('w') as out:
            for w in ((2,), (1, 1)):
                for j in range(len(w)+1):
                    k = m-5-j
                    s = k*cap(m, 3)+j*cap(m, 4)-comb(m, 4)-2*comb(m-1, 3)+42-m
                    if s < 0 or m == 13 and j == 0:
                        continue
                    for row in patterns(m, w, tuple(range(j))):
                        print(len(w), j, s, *row, file=out)
                        count += 1
        print(m, "points,", count, "cases")
    for m, low in ((9, 50), (10, 63)):
        catalog(m, low, folder / f"list{m}")


if __name__ == "__main__":
    generate(Path(sys.argv[1]))

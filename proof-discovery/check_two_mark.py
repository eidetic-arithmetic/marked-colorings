"""Small finite checks for Two-Mark-Loss.md. No index, packages or network."""
import contextlib
import io
import sys
from pathlib import Path
from itertools import combinations, combinations_with_replacement, permutations
from math import comb


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    sets = sorted(combinations(range(10), 7), key=lambda s: s[::-1])
    shadow, feasible = set(), []
    for b, block in enumerate(sets, 1):
        shadow.update(combinations(block, 3))
        a = comb(10, 3) - len(shadow)
        if a >= b:
            feasible.append((a, b))
    assert max(a+b for a, b in feasible) == 86
    assert max(a+2*b for a, b in feasible) == 108
    pairs = list(combinations(range(4), 2))
    for left in pairs:
        for right in pairs:
            assert any(all(i != j for i, j in zip(left, p)) for p in permutations(right))
    assert max(240+b+3*(86-b) for b in range(1, 86)) == 496
    assert 120 + 2*86 + 2*120 <= 540
    assert 10*86//2 <= 480
    bills = []
    for stars in combinations_with_replacement(range(10), 6):
        t = 9-sum(stars)
        if t < 0:
            continue
        waste = 120*sum(max(0, i+j-3) for i, j in combinations(stars, 2))
        price = 60*t+waste
        if price < 180:
            assert stars == (1,1,1,1,1,2) and t == 2
            price = 10*120 - 2*480
        bills.append(price)
    assert min(bills) == 180
    print(len(sets), "colex prefixes,", len(bills), "star profiles, lower bound", min(bills))


def transfer():
    here = Path(__file__).resolve().parents[1]
    sys.path.insert(0, str(here / "research/marked-coloring-costs/stahl-next"))
    from four_remainder import check as prices

    gaps = []
    for m in range(11, 21):
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            prices(m)
        row = list(map(int, out.getvalue().split()))
        assert len(row) == 10 and row[0] == m
        gaps.extend(row[-3:] if m >= 12 else row[-2:])
        assert (m-9)*(m+2) <= 242
        assert m-10+3*(m+1) <= 73
        assert m-11+m+1 <= 30
    gaps.extend((15018759-100*(10*8553+4*6518+6*6348),
                 15018759-100*(8*8553+3*7848+4*6518+5*6348)))
    assert min(gaps) == 12160 and min(gaps) > 10600
    assert 420 > max(242, 276)+106 and 180 > max(73, 55)+106
    assert comb(11,5)-30-106 > 11*126//6 + 9
    assert 825+7*725+2*675+30+106 == 7386 < 45*comb(11,3)
    print(len(gaps), "price gaps, minimum", min(gaps), "hundredths, four-name bound 107")


if __name__ == "__main__":
    check()
    transfer()

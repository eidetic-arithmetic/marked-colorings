"""Six remaining colors, with a choice of cycle length."""
from collections import Counter
from math import comb

from five import forest
from residual_payments import certificate
from upper25_adaptive import absorbs, hide, subcounts, survivors
from upper25_thirteen import incidences


def verify():
    if not __debug__:
        raise RuntimeError("Enable assertions")

    need = comb(15, 5) + 3*comb(14, 4) - 2*comb(12, 2) - 3*11
    assert need == 5841 and need > max(8*726, 876+7*696)
    for triples, sites in [(1, 0), (0, 3)]:
        assert forest(sites+1, 2, 3+triples, 0)
        assert forest(sites, 2, 2+triples, 1)
    print("Fifteen, three units", need, "four schedules")

    for order, sizes, room, expected in [
            (15, (3, 4, 4, 4, 4), 987, 7),
            (15, (4, 4, 4, 4, 4), 932, 3),
            (16, (2, 2, 4, 4, 4, 4), 1352, 3),
            (17, (2, 3, 4, 4, 4, 4), 2040, 2)]:
        z = order-1-len(sizes)
        n = 0
        for counts in survivors((order, 4, z, sizes, room)):
            for chosen in subcounts(counts[:5], z-6):
                if not hide(order, sizes[:-1], chosen):
                    continue
                if order == 15 and not absorbs(12, sizes[:-1], chosen):
                    continue
                if order == 17:
                    assert all(hide(order, sizes[:-1], sub) for sub in subcounts(chosen, 3))
                print(order, sizes, counts, chosen)
                break
            else:
                raise AssertionError(counts)
            n += 1
        assert n == expected

    # Inspect the unique case left for an ordinary pair on eighteen.
    sizes = (2, 4, 4, 4, 4, 4)
    counts = Counter()
    for w, rows in incidences(18, 4, sizes):
        counts[certificate(w, rows)] += 1
        if certificate(w, rows) == "open":
            assert w == (1, 1, 1, 1) and rows.count(15) == 2
            others = [r for r in rows if r != 15]
            used = 15
            for r in others:
                assert not used & r
                used |= r
            assert used == (1 << 18)-1
    assert sum(counts.values()) == 619 and counts["open"] == 1
    print("Eighteen, repeated four-mark row", counts["open"])


if __name__ == "__main__":
    verify()

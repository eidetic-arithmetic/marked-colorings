"""Maximum union and size tradeoffs for two colors. See Opposite-Shifts.md."""
from functools import cache
from itertools import combinations
from math import comb


ELEVEN_RECORDS = ((0, 336), (13, 337), (18, 338), (23, 339), (26, 340),
           (28, 341), (30, 342), (33, 343), (35, 344), (37, 345),
           (38, 346), (41, 347), (43, 349), (46, 350), (48, 353),
           (51, 354), (53, 357), (56, 358), (58, 362))


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


def ideals(k):
    sites = list(combinations(range(2*k), k))
    number = {a: i for i, a in enumerate(sites)}
    N = len(sites)
    down = [sum(1 << j for j, b in enumerate(sites)
                if all(x <= y for x, y in zip(b, a))) for a in sites]
    up = [sum(1 << j for j in range(N) if down[j] >> i & 1) for i in range(N)]
    assert all(sites[N-1-i] == tuple(t for t in range(2*k) if t not in a)
               for i, a in enumerate(sites))
    bad = sum(1 << i for i in range(N) if down[i] >> (N-1-i) & 1)
    good = sum(1 << (N-1-i) for i in bits(bad))
    assert not (good & bad)

    @cache
    def pivot(left):
        return max(bits(left & ((1 << (N//2))-1)),
                   key=lambda i: min((down[i] & left).bit_count(),
                                     (up[i] & left).bit_count()))

    def visit(left, chosen):
        if not left:
            assert chosen.bit_count() == N//2
            yield chosen
            return
        i = pivot(left)
        for j in (i, N-1-i):
            decided = down[j] | up[N-1-j]
            assert not (up[N-1-j] & (chosen | down[j]))
            yield from visit(left & ~decided, chosen | down[j])

    masks = list(visit(((1 << N)-1) & ~(bad | good), good))
    assert len(set(masks)) == len(masks)
    return number, masks


def lifts(k, n, number, masks):
    """Group sites by their projection in each of the two ground orders."""
    def index(a):
        return number[tuple(min(x, k+i) for i, x in enumerate(a))]

    direct = [0]*len(number)
    reverse = direct.copy()
    for t, a in enumerate(combinations(range(n), k)):
        direct[index(a)] |= 1 << t
        reverse[index(n-1-x for x in reversed(a))] |= 1 << t
    pairs = []
    for mask in masks:
        forward = sum(direct[i] for i in bits(mask))
        backward = sum(reverse[i] for i in bits(mask))
        assert forward.bit_count() == backward.bit_count()
        pairs.append((forward.bit_count(), forward, backward))
    return sorted(pairs, reverse=True)


def check(n, target, number, masks):
    k = 5
    families = lifts(k, n, number, masks)
    star = comb(n-1, k-1)
    assert families[0][0] == star
    # Also test the stability bound at twelve, without skipping smaller unions.
    cutoff = 532 if n == 12 else target
    tested = winners = 0
    strongest_nonstar = 0
    frontier = [0]*(2*star-cutoff+1)
    for i, (s, x, _) in enumerate(families):
        if 2*s < cutoff:
            break
        for j in range(i, len(families)):
            t, _, y = families[j]
            if s+t < cutoff:
                break
            tested += (s+t >= target)
            u = (x | y).bit_count()
            assert u <= target
            if n == 12 and s < star:
                strongest_nonstar = max(strongest_nonstar, u)
            winners += (u == target)
            charge = 2*star-s-t
            frontier[charge] = max(frontier[charge], u)
            if n == 11 and charge <= 57:
                assert u + 2*(57-max(20, charge))//3 <= 362
    assert winners
    if n == 12:
        assert strongest_nonstar == 532
        print("largest union of two nonstar lifts", strongest_nonstar)
    print(n, tested, winners, target, comb(n, k)-target)
    peaks = []
    for loss, u in enumerate(frontier):
        if not peaks or u > peaks[-1][1]:
            peaks.append((loss, u))
    if n == 11:
        assert tuple(peaks) == ELEVEN_RECORDS
    print("record unions by combined charge", peaks)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions required")
    number, masks = ideals(5)
    assert len(masks) == 37145
    print("ideals", len(masks))
    print("order tested winners maximum missed")
    for n, target in [(11, 362), (12, 540), (13, 825)]:
        check(n, target, number, masks)

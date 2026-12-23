"""Cycle completions after fixing a matching on ten or eleven points."""
from itertools import combinations, permutations, product


def orders(n):
    for pairs in permutations(range(1,5)):
        for flips in product(range(2), repeat=4):
            line = (0,1) + tuple(x for i,b in zip(pairs,flips)
                                 for x in (2*i+b,2*i+1-b))
            if n == 10:
                yield line
            else:
                for i in range(2,11,2):
                    yield line[:i]+(10,)+line[i:]


def verify(n, limit, deletions):
    cycles = list(orders(n))
    sets = [s for s in combinations(range(n),4) if len({i//2 for i in s}) == 4]
    assert len(sets)*deletions < (limit+1)*len(list(combinations(range(n),4)))
    stable = [sum(1 << j for j,c in enumerate(cycles)
                  if all(c[i] not in s or c[i-1] not in s for i in range(n)))
              for s in sets]

    def check(start, left, available):
        assert available, "all completions forbidden"
        if left == 0:
            return
        sizes = sorted(((available & s).bit_count() for s in stable[start:]),
                       reverse=True)
        if sum(sizes[:left]) < available.bit_count():
            return
        for i in range(start, len(sets)-left+1):
            check(i+1, left-1, available & ~stable[i])

    full = (1 << len(cycles))-1
    # The matching stabilizer is transitive on sets omitting the singleton,
    # and also on those containing it. Test each possible first orbit.
    for singleton in ([False, True] if n == 11 else [False]):
        i = next(i for i,s in enumerate(sets) if (10 in s) == singleton)
        mask = stable.pop(i)
        check(0, limit-1, full & ~mask)
        stable.insert(i, mask)
    print(n, len(sets), len(cycles), limit, 'survivors checked')


if __name__ == '__main__':
    verify(10, 5, 15)
    verify(11, 4, 10)

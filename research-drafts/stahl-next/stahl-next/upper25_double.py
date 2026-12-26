"""Five marks at 25 with a double. See Upper-25-Rainbow.md."""
from rainbow_double26 import check
from rainbow_joint25 import cover, options


def variants(triples):
    for e in triples:
        # Untouched marks are interchangeable. Bit 12 is the double.
        assert all(j != 12 for i, j in e)
        yield e
        for m in sorted({j for i, j in e if j >= 8}):
            yield tuple((i, 12 if j == m else j) for i, j in e)


def verify():
    common = ((0, 8), (1, 8), (2, 8))
    triples = set(cover()) - {common}
    if len(triples) != 21 or any(not (row & triples) and row != {common}
                                for row in options()):
        raise ValueError('incomplete coverage')
    rows = list(variants(sorted(triples)))
    if len(rows) != 34:
        raise ValueError('missing placements')
    for e in rows:
        _, count = check(e)
        if count == 'SAT':
            raise ValueError(e)
        print(e, count, flush=True)
    print('All 34 additional contradictions verified')


if __name__ == '__main__':
    verify()

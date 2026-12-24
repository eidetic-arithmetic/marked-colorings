"""Forward differences for five-set bounds on every retained ground of size >= 12."""
from math import comb as C

from laminar import L, triangle


def differences(values):
    # Every expression tested is a polynomial of degree at most four on m >= 12.
    result = []
    while values:
        result.append(values[0])
        values = [y-x for x, y in zip(values, values[1:])]
    return result


def comparisons(m, caps):
    T = caps(m)
    for t in range(5):
        for q in range(t+1, 6):
            missing = sum(C(m-6-i, 3) for i in range(q-t))
            yield T[t]-T[q]+missing

    yield T[3]-triangle(m)
    for t in (2, 3):
        n, u = m-1-t, 5-t
        common = C(n-1, u-1)+C(n-1, 3)-C(n-1-u, 3)+1
        yield T[t]-L(m, t)-common
    yield T[3]-L(m, 3)-C(m-4, 2)
    yield T[4]-L(m, 4)-(m-5)


def verify(caps):
    gaps = [differences(v) for v in zip(*(comparisons(m, caps) for m in range(12, 17)))]
    assert len(gaps) == 20 and min(min(gap) for gap in gaps) >= 0
    assert min(gap[0] for gap in gaps[:15]) == 11
    print('Retained five-set gaps', len(gaps), 'least new-pair gain', 11)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps
    verify(caps)

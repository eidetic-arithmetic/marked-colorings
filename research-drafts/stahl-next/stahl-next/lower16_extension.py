"""Four extensions at order sixteen. See Lower-Extension.md."""
from thirteen import K


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    assert all(K(g, 10, 4) > 535+g for g in range(68, 179))
    assert K(2, 9, 3) == 112
    for g in range(39, 68):
        for b in range(18, g-1):
            assert max(K(b, 10, 4), K(g-b, 9, 4))+K(g-b, 9, 3) > 535+g

    for n, expected in enumerate((122, 112, 102, 93), 12):
        bound = max(12*n-11*large-10*b for large in range(n-3)
                    for b in range(n-large+1)
                    if 429*n-220*large+97*max(0, 4-b) <= 5187)
        assert bound == expected
        print(n, 'classes, at most', bound, 'errors')


if __name__ == '__main__':
    verify()

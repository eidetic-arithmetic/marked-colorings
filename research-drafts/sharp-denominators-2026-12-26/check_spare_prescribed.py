"""Check sparse links, background isolation and same-assignment contrasts."""

from itertools import permutations, product
from fractions import Fraction


def check_links(d):
    shifts = [i+2*d*i*i for i in range(1, d+1)]
    N = 2*max(shifts)+1
    assert len({(x-y) % N for x in shifts for y in shifts if x != y}) == d*(d-1)

    def neighbors(v):
        side, i = v
        sign = 1-2*side
        return {(1-side, (i+sign*x) % N) for x in shifts}

    u = 0, 0
    for v in neighbors(u):
        left = neighbors(v)-{u}
        right = neighbors(u)-{v}
        assert len(left) == len(right) == d-1 and not left & right
        assert all(not neighbors(x) & right for x in left)
        for w in left | right:
            active = neighbors(w) & {u, v}
            assert len(active) == 1
            for needed in range(3):
                assert any(z != needed for z in (w[0], 2))


def check_phis():
    for m in range(4, 24, 2):
        for a, b, c in permutations(range(3)):
            phi = {a: 1, b: 0, c: -1}
            for j in range(1, m):
                out = [[c if t % 2 == h else b if t <= j else a
                        for t in range(1, m+1)] for h in (0, 1)]
                diff = [phi[x]-phi[y] for x, y in zip(*out)]
                vector = [x-2*(-1)**i for i, x in enumerate(diff)]
                assert vector == [-(-1)**i if i < j else 0 for i in range(m)]


def check_count():
    for delta, ell in product(range(5, 26), range(1, 100)):
        D = 51
        d = (delta-4)*D
        H = 2*(2*(d+2*d**3)+1)
        B = H*D*(delta-2)//2
        J = max(ell, delta-2)
        assert 2*B <= J*H*D
        # The second equation lies outside the first collection.
        assert B >= H*D
        for b in (0, H*D-1, B-1):
            assert b//(H*D) < (b+B)//(H*D) < J
        assert B == H*D + H*d//2
        assert Fraction(J*H*D, B) == max(2, Fraction(2*ell, delta-2))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    for degree in range(1, 31):
        check_links(degree)
    check_phis()
    check_count()
    print("sparse links, integer contrasts and slot counts verified")

"""Small diversities and forced pairs for the eleven-point loss problem."""
from thirteen import K, force_points, small
from wide_fourteen import SLOPES


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    floor = [K(g, 5, 4)-g for g in range(8)]
    assert floor == [0, 4, 7, 9, 10, 10, 9, 12]
    assert all(K(g, 5, 4)-g >= 14 for g in range(8, 21))
    for L, expected in [(14, [8, 11, 21]), (15, [8, 9, 10, 11, 20, 21])]:
        # Larger diversities use the triangle table at sizes 195 and 196.
        below = [g for g in range(8, 42-2*(21-L)) if K(g, 5, 4) <= L+g]
        assert below == expected
        for g in below:
            if L == 15 and g == 8:
                nodes = small(8, 15, 2, 0, 10)
                assert nodes == 55625
                print("two common points at charge 15, diversity 8, nodes", nodes)
            else:
                force_points(g, L, 0, 3, 10, SLOPES)
        print("charge", L, "below triangle range", below)


if __name__ == "__main__":
    check()

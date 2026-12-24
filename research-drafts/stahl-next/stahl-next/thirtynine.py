"""Certificates for all remaining profiles at 39. See thirtynine.md."""
from math import comb as C
from forty import unit_bound
from pair_approximation import verify as verify_approximation

PRICE = 1850
CAP = 9318
APPROX = (9232, 7258, 68)

# Same fixed-point convention as forty.py.
SLOPES = {
    1: [
        (-185000000, -5593150, 4318055, -1147433, 148904),
        (2809348780, -155084011, 4731647, -135166, 43574),
        (1140562245, -107126531, 8092024, -413131, -98604),
        (252600000, -52702041, 7927114, -1068471, 0),
    ],
    2: [
        (-185000000, -1215306, 2378717, -703793, 89624),
        (1626216893, -82665585, 2047699, -64234, 509),
        (775921429, -65842143, 2832984, 0, 0),
    ],
    3: [
        (-187511704, 837235, 1585925, -529488, 66023),
        (603866667, -48413333, 2690938, -179006, -27747),
        (-377402424, 47968485, -6991002, 0, 0),
    ],
}
TESTS = {
    1: [-4, 7, 8, -8, 9, 11, 11, 12, 13, 14, 15, 16, 16, 17, 17, 18, 18, 19, 19, 19, 19, 18],
    2: [-4, -6, -7, 9, 10, 10, 11, 11, 13, 15, 16, 17, 18, 19, 18, 18, 18, 18, 18],
    3: [0, -6, -7, 10, -10, -11, -11, -11, -12, -12, -12, -12, -12, -12, -12, -12, -12, -12],
}


def verify(caps, profile, multi_crossing):
    verify_approximation()
    zero, one, tail = APPROX
    assert max(zero, one+PRICE, tail+5*PRICE, 3*PRICE) <= CAP
    for t in range(2, 6):
        assert caps(39)[t] - C(38, 4) + C(38-t, 4) + t*PRICE <= CAP
    for z in range(1, 4):
        margin = unit_bound(z, profile, 39, PRICE, CAP, SLOPES, TESTS)
        assert margin > 138
        print(39, z, 'unit margin', margin)

    # Support, extra unit, max marked leaves, marked price, edge price, discount.
    rows = [
        (1, 1, 3, 4230, 17273551, 6514719),
        (2, 1, 3, 5020, 16460195, 8890736),
        (3, 1, 3, 4985, 14066102, 8392013),
        (4, 1, 3, 4594, 12100147, 7617983),
        (5, 1, 4, 3855, 11937686, 3824365),
        (4, 0, 3, 4594, 12100147, 7617983),
        (5, 0, 3, 4594, 10097211, 8687211),
        (6, 0, 4, 3855, 10368805, 3824365),
        (7, 0, 4, 3855, 8907857, 3824365),
    ]
    for z, extra, leaves, y, p, u in rows:
        tables = APPROX if z == 1 else None
        gain = multi_crossing(39, z, y, p, u, extra, leaves, tables)
        assert gain > 138*10000, (z, extra, gain)
    return {(39, z, z) for z in range(1, 8)} | {(39, z+1, z) for z in range(1, 6)}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, profile, multi_crossing
    verify(caps, profile, multi_crossing)

"""Two-endpoint pair purchases and simultaneous prices at 38. See thirtyeight.md."""
from math import comb as C
from forty import unit_bound
from purchase import verify as verify_purchases

PRICE = 1490
CAP = 5*PRICE + 66

SLOPES = {
    1: [
        (-107725988, -8384043, 3779353, -1025112, 149912),
        (2434280000, -129081667, 3464671, 13602, 959),
        (668500000, -73250000, 6782945, -605339, -7868),
    ],
    2: [
        (-149264178, 88059, 1757443, -599659, 86316),
        (1121000000, -64703472, 2214823, -137628, 13210),
        (-12500000, 10000000, -2888265, 0, 0),
    ],
    3: [
        (-157142332, 2714111, 993775, -441776, 63325),
        (892317656, -45951294, 1153749, -126012, 24090),
        (414347619, -37414762, 1544538, 0, 0),
    ],
    4: [
        (-205632659, 13941492, -934341, -185475, 41003),
        (350756250, -30305625, 1856035, -242770, 18589),
        (45600000, 19600000, -3712500, 0, 0),
    ],
    5: [
        (160980000, -22364444, 2051315, -349260, 42203),
        (-170743460, 7615833, -408461, -173442, 33534),
        (391699677, -26967419, 1078443, -175161, 27485),
        (-137140000, 18460000, -2955417, 0, 0),
    ],
}
TESTS = {
    1: [0, 7, 8, -8, -8, -8, -9, 10, 11, 13, 14, 15, 16, 17, 17, 18, 18, 19, 18, 18, 18],
    2: [-5, 8, 9, 9, 10, 10, 11, 13, 14, 14, 14, -13, -13, -13, 13, -12, -12, -12],
    3: [-4, -4, -6, -6, -8, -8, 11, 12, 12, 13, 13, -13, -13, -13, -13, 14, -14],
    4: [-4, -5, -6, -6, -7, -7, -8, -8, -9, -10, -10, -11, -11, -12, 13, 13],
    5: [-3, -4, -5, -5, -6, -7, (-7, -8), (99, 9), (99, 9), (-10, 99), (-11, 99), (-9, -10), -10, -10, 11, 11],
}


def verify(caps, profile, multi_crossing):
    verify_purchases()
    for t in range(2, 6):
        assert caps(38)[t] - C(37, 4) + C(37-t, 4) + t*PRICE <= CAP
    for z in range(1, 6):
        margin = unit_bound(z, profile, 38, PRICE, CAP, SLOPES, TESTS)
        print(38, z, 'unit margin', margin, flush=True)
        assert margin > (695 if z == 1 else 134)

    # Mass in excess of support, first support size, rows in support order.
    data = [
        (2, 1, [(4429, 18652500, 0), (5474, 15549600, 7864123),
                (5109, 13045975, 7745297), (4697, 11170372, 7014561)]),
        (1, 1, [(7408, 18652500, 14644579), (5474, 15549600, 7864123),
                (5109, 13045975, 7745297), (4697, 11170372, 7014561),
                (4694, 9252557, 8032255), (3950, 9494591, 3551175)]),
        (0, 6, [(4694, 7473376, 8032255), (3950, 8104306, 3551175),
                (4239, 7316000, 3811056)]),
    ]
    proved = {(38, z, z) for z in range(1, 6)}
    for extra, first, rows in data:
        for z, (y, p, u) in enumerate(rows, first):
            leaves = 2 if (z, extra) == (1, 1) else 3 if z+extra <= 6 else 4
            margin = multi_crossing(38, z, y, p, u, extra, leaves)
            assert margin > 134*10000, (z, extra, margin)
            proved.add((38, z+extra, z))
    return proved


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from five import caps, profile, multi_crossing
    verify(caps, profile, multi_crossing)

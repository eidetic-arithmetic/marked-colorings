"""Ten marks at sixteen. See Sixteen-Triangles.md."""
from math import comb
from triple_units import possible
from ten_ceiling import candidates, charges, caps, hm_room
from paid_centers import long_gap
from wide_fourteen import SLOPES, force_points, K

if not __debug__:
    raise RuntimeError("Assertions required")

for g in range(15, 937):
    if K(g, 10, 4) > 465+g:
        continue
    if g >= 287:
        assert 1365-K(g, 10, 4) <= 430
    elif g >= 250:
        force_points(g, 465, 0, 2, 15, SLOPES)
    else:
        force_points(g, 465, 0, 3, 15, SLOPES)
for f in range(900, 937):
    assert (16*1001*(490*f*f-28*f*4368) >
            182*4368*(16*430-5*f)*(5*f-16*(f-731)))

charge, slack = charges(16, caps)
bounds = {}
for row, c in candidates(16, 10, 6):
    n, W, j, d, a, u, k, f = row
    U = u-k
    assert c == 0 and U <= 3
    if U >= 2:
        assert hm_room(row, c, charge, slack, 2, 1, repeated=True) < 0
    for h in range(min(U, k)+1):
        lost = max(0, h+k-6) if k >= 5 else 0
        room = hm_room(row, c, charge, slack, U, h, lost)
        if room < 0:
            continue
        assert j in (4, 5) and u in (6, 7)
        if j == 4:
            limit = room//long_gap(16-U)
            if not possible(4, u+2*(a+d), a, d, limit, min(2*d, limit)):
                continue
            assert d == 0 and not possible(4, u+2*a, a, 0, 5, 0)
        p = 16 if u == 6 else 16-U
        if p == 16:
            room = slack(16, j, d, a, u)
        if j == 4:
            room -= 6*long_gap(p)
        key = j, p, u, d, a
        bounds[key] = max(bounds.get(key, 0), room)
        assert comb(p-1, 4)-charge(p)[0]-room >= {16:900,15:672,14:517}[p]
        for t in range(1, j+1):
            for m in range(10, 10+t):
                price = u+12*d+2*a+(m-6)*(room//long_gap(p))
                if j == 4:
                    price = u+a*(m-4)
                price += (j-t)*comb(m-3, 2)
                floor = {10:126, 11:85}.get(m, 81)
                floor = {(2,11):121, (3,11):134, (3,12):108,
                         (4,11):96, (4,12):128}.get((t,m), floor)
                assert price < floor, (row, t, m, price, floor)
print(bounds)

"""Opposite-Repairs.md. Four small classes at sixteen."""
from wide_fourteen import K, SLOPES, force_points
from ten_ceiling import candidates, charges, caps
from triple_units import possible

if not __debug__:
    raise RuntimeError("Assertions required")

for g in range(15, 937):
    if K(g, 10, 4) > 490+g:
        continue
    D = 1365-K(g, 10, 4)
    for f in range(875, 937):
        if 16*D < 5*f:
            continue
        if (16*1001*(490*f*f-28*f*4368) <=
                182*4368*(16*D-5*f)*(5*f-16*(f-731))):
            force_points(g, 490, 1, 2, 15, SLOPES)
            break

charge, slack = charges(16, caps)
for row, c in candidates(16, 9, 4):
    n, W, j, d, a, u, k, f = row
    if j != 4:
        continue
    room = slack(16, j, d, a, u)-4*(936-874)
    limit = room//27
    if u > k:
        projected = slack(15, j, d, a, u-2)+2-4*(731-671)
        limit = min(limit, projected//20)
    assert limit < 0 or not possible(4,u+2*(a+d),a,d,limit,min(limit,2*d))
print("Four small classes excluded at mass nine")

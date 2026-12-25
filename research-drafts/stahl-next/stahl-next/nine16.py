"""Final mass-nine checks at sixteen. See Opposite-Repairs.md."""
from wide_fourteen import K, SLOPES, force_points
from high16 import left
from math import comb
if not __debug__:
    raise RuntimeError("Assertions required")
assert left == {(0,5,5,4,110),(0,6,4,3,55),(0,6,4,4,25),(1,4,5,4,75)}
for g in range(13,937):
    if K(g,10,4)>454+g:
        continue
    D = 1365-K(g,10,4)
    for f in range(911,937):
        if 16*D < 5*f:
            continue
        if (16*1001*(490*f*f-28*f*4368) <=
                182*4368*(16*D-5*f)*(5*f-16*(f-731))):
            assert g<=66 or g>202
            force_points(g,454,0,3 if g<=66 else 2,15,SLOPES)
            break
for t in range(2,6):
    assert 4*(330-comb(12-t,5-t)) >= 329*(t-1)
assert 329*(11*6-39)>4*(198+330*6)
print("Order sixteen, mass nine checks passed")

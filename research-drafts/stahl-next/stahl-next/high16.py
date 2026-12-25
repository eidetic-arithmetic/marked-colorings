"""Six and seven small classes at mass nine. See Opposite-Repairs.md."""
from ten_ceiling import candidates, caps, charges, hm_room

if not __debug__:
    raise RuntimeError("Assertions required")

charge, slack = charges(16, caps)
left = set()
for row, c in candidates(16,9,4):
    n,W,j,d,a,u,k,f = row
    if j < 6:
        continue
    U = u-k
    if U >= 2:
        assert hm_room(row,c,charge,slack,2,1,repeated=True) < 0
    if U == 3:
        assert k == 4
        assert all(hm_room(row,c,charge,slack,3,h) < 0 for h in range(3))
        continue
    for h in range(U+1):
        lost = max(0,h-1) if k == 4 else 0
        room = hm_room(row,c,charge,slack,U,h,lost)
        if room < 0:
            continue
        assert j == 6
        if U == 2:
            assert room <= 51
            assert 2*(558-516) > room
            continue
        left.add((d,a,u,k,room))
print(sorted(left))

"""Six-unit marked center at the old ceiling. See Fourteen-Columns.md."""
from itertools import combinations, combinations_with_replacement
from unit_profiles27 import top


def verify():
    if not __debug__:
        raise RuntimeError("Assertions required")
    for n in range(16,28):
        for r,c,h,room in top(6,1,n-12,n):
            if h or r[-1]>1:
                continue
            assert (n>=25 and r[2:5]==(4,4,1) and c==0 and room<=36 or
                    n>=26 and r[2:5]==(5,3,1) and c==1 and room<=32)
    sites = [set(x+(y,)) for x in combinations(range(7),4) for y in range(7,13)]
    least = min(sum(max(0,2-sum(v in site for v in centers)) for site in sites)
                for centers in combinations_with_replacement(range(13),4))
    print('minimum column deficit',least)
    assert least==24


if __name__=='__main__':
    verify()

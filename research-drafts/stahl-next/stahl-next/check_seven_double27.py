"""Six units and one double. See Coexistence.md."""
from pathlib import Path
from check28 import margin
from five import caps
import double_ceiling, no_marked_seven

def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    double_ceiling.verify(7)
    no_marked_seven.verify()
    missing = {(b,l,e,n,t) for b in (1,2) for l in range(5) for e in range(131)
               for n in range(4) for t in (-1,1)}
    gaps = []
    for line in Path(__file__).with_name('seven_double27.txt').read_text().splitlines():
        b,l,a,h,n,p,w,q,*row = map(int,line.split())
        assert 0<=l<5 and 0<=a<=h<=130 and b in (1,2)
        gap = margin(27,caps,7,1,0,l,0,260,a,h,tuple(row),b,(),p,w,n,q)
        assert gap>0,(b,l,a,h,n,p,w,q,gap)
        gaps.append(gap)
        for t in (-1,1):
            if t*q>=0:
                missing.difference_update((b,l,e,n,t) for e in range(a,h+1))
    print("rows",len(gaps),"minimum",min(gaps),"missing",len(missing))
    assert not missing, sorted(missing)[:30]

if __name__ == '__main__':
    check()

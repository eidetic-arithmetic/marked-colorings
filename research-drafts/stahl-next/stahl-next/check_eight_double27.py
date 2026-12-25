"""Order 27, seven units and one double. See Coexistence.md."""
from pathlib import Path
from check28 import margin
from five import caps
from double_ceiling import verify

def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify(8)
    missing = {(e,l,t) for e in range(136) for l in range(5) for t in (-1,1)}
    gaps = []
    for line in Path(__file__).with_name('eight_double27.txt').read_text().splitlines():
        l,a,b,p,*row = map(int,line.split())
        assert 0<=l<=5 and 0<=a<=b<=135
        gap = margin(27,caps,8,1,0,l,0,270,a,b,tuple(row),0,(),p)
        assert gap>0,(l,a,b,p,gap)
        gaps.append(gap)
        for t in (-1,1):
            if t*p>=0:
                missing.difference_update((e,j,t) for e in range(a,b+1)
                                          for j in (range(5) if l==5 else (l,)))
    print("rows",len(gaps),"minimum",min(gaps),"missing",len(missing))
    assert not missing, sorted(missing)

if __name__ == '__main__':
    check()

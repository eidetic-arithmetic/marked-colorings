"""Finish the marked HM branch with five units and a double."""
from pathlib import Path
from check28 import margin
from five import caps
from six_ceiling import verify

def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()
    gaps = []
    missing = {(l,e) for l in range(4) for e in range(126)}
    for line in Path(__file__).with_name('six_core27.txt').read_text().splitlines():
        case,l,a,b,n,p,w,v,core,stray,*row = map(int,line.split())
        assert (case,n,p)==(2,-1,0) and 0<=l<=3 and 0<=a<=b<=125
        assert l!=2 or row[31]>=row[32]
        gap = margin(27,caps,6,1,case,l,0,250,a,b,tuple(row),0,hit=w,number=0,
                     bonus=v,core=core,stray=stray)
        assert gap>0,(l,a,b,gap)
        gaps.append(gap)
        missing.difference_update((l,e) for e in range(a,b+1))
    print('rows',len(gaps),'minimum',min(gaps),'missing',len(missing))
    assert not missing,sorted(missing)

if __name__=='__main__':
    check()

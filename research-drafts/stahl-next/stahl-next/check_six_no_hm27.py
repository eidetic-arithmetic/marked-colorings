"""Five units and one double without a marked HM center."""
from pathlib import Path
from check28 import margin
from five import caps
from six_ceiling import verify

def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    verify()
    missing = {(c,l,e,n) for c in (3,4,5) for l in range(4 if c==3 else 1)
               for e in range(126) for n in range(4)}
    gaps = []
    for line in Path(__file__).with_name('six_no_hm27.txt').read_text().splitlines():
        c,l,a,b,n,p,w,v,j,*row = map(int,line.split())
        assert 0<=a<=b<=125 and c in (3,4,5) and 0<=l<4
        assert -1<=n<=3 and (n!=-1 or p==0)
        assert l!=2 or row[31]>=row[32]
        gap = margin(27,caps,6,1,c,l,0,250,a,b,tuple(row),0,(),p,w,max(0,n),0,v,j)
        assert gap>0,(c,l,a,b,n,gap)
        gaps.append(gap)
        missing.difference_update((c,l,e,i) for e in range(a,b+1)
                                  for i in (range(4) if n<0 else (n,)))
    print("rows",len(gaps),"minimum",min(gaps),"missing",len(missing))
    assert not missing,sorted(missing)[:20]

if __name__=='__main__':
    check()

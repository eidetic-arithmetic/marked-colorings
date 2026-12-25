"""Nine units at order 27. See Coexistence.md."""
from pathlib import Path
from check28 import margin
from five import caps
from nine_ceiling import verify

def check():
    if not __debug__:
        raise RuntimeError('Assertions required')
    verify()
    missing = {(e,x,t) for e in range(136) for x in range(max(0,2*e-6)+1)
               for t in (-1,1)}
    gaps = []
    for line in Path(__file__).with_name('nine27.txt').read_text().splitlines():
        a,b,x,y,zero,*prices = map(int,line.split())
        assert 0<=a<=b<=135 and 0<=x<=y<=270
        gap = margin(27,caps,9,0,0,5,x,y,a,b,tuple(prices[8:]),0,tuple(prices[:8]),zero)
        assert gap>0,(a,b,x,y,gap)
        gaps.append(gap)
        for t in (-1,1):
            if t*zero>=0:
                missing.difference_update((e,j,t) for e in range(a,b+1) for j in range(x,y+1))
    print('rows',len(gaps),'minimum',min(gaps),'missing',len(missing))
    assert not missing,sorted(missing)[:20]

if __name__=='__main__':
    check()

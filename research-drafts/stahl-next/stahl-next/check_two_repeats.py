"""Two repeated pure exceptions. See Facet-Overlap.md."""
from pathlib import Path
from check28 import margin
from five import caps


def check():
    if not __debug__:
        raise RuntimeError("Assertions required")
    remaining=set(range(121))
    gaps=[]
    for line in Path(__file__).with_name('two_repeats.txt').read_text().splitlines():
        a,b,core,empty,*rest=map(int,line.split())
        assert 0<=a<=b<=120
        tails,row=tuple(rest[:8]),tuple(rest[8:])
        value=margin(27,caps,6,0,5,0,0,240,a,b,row,0,tails,core=core,gaps=empty)
        print(a,b,value)
        assert value>0
        gaps.append(value)
        remaining.difference_update(range(a,b+1))
    assert not remaining
    print(len(gaps),min(gaps))


if __name__=='__main__':
    check()

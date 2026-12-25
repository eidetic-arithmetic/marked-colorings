"""Check the six-unit branch with a marked HM center at 27."""
from pathlib import Path
from check28 import margin
from five import caps


def test(data):
    l,a,b,x,y,adj,core,stray,pm,*rest = data
    limits,tails,row = map(tuple,(rest[:4],rest[4:12],rest[12:]))
    assert l!=2 or row[31]>=row[32]
    assert 0<=l<=3 and 0<=a<=b<=120 and 0<=x<=y<=240
    return margin(27,caps,6,0,2,l,x,y,a,b,row,0,tails,bonus=adj,
                  core=core,stray=stray,pairmax=pm,limits=limits)


def check():
    if not __debug__:
        raise RuntimeError('Assertions required')
    gaps=[]
    missing={(l,k,e) for l in range(4) for k in (2,9) for e in range(121)}
    for line in Path(__file__).with_name('six_unit.txt').read_text().splitlines():
        data=list(map(int,line.split()))
        l,a,b,x,y=data[:5]
        assert (x,y)==(0,240)
        gap=test(data)
        assert gap>0, (data[:13],gap)
        gaps.append(gap)
        missing.difference_update((l,data[9],e) for e in range(a,b+1))
    print('rows',len(gaps),'minimum',min(gaps),'missing',len(missing))
    assert not missing


if __name__=='__main__':
    check()

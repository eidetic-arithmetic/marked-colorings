"""All twelve orders. Run with assertions enabled, see Unit-Blocks.md."""
from unit_profiles27 import top


def verify():
    if not __debug__:
        raise RuntimeError('Assertions required')
    for n in range(16,28):
        for z,k in ((6,0),(7,0),(7,1),(7,2),(8,0),(8,1)):
            assert not top(z,k,n-13+k,n), (n,z,k)
        assert not top(8,0,n-14,n), n
        rows = top(8,2,n-11,n)
        for r,c,h,room in rows:
            assert h==2
            assert r[-1]>=4 or (r[2:5]==(4,3,3) and r[-1]==3 and c==0 and room<=33), (r,c,h,room)
        other = top(8,3,n-10,n)
        for r,c,h,room in other:
            assert h in (1,2) and r[-1]>=4 and room<=44, (r,c,h,room)
        print(n,len(rows),len(other),flush=True)


if __name__ == '__main__':
    verify()

"""One double at seven or eight marks. See Coexistence.md."""
from ten_ceiling import candidates, charges, caps, hm_room, hm_test

def verify(z):
    if not __debug__:
        raise RuntimeError("Assertions required")
    penalties = {8: [(0,), (0,0), (0,1,1)], 7: [(0,), (0,1)]}[z]
    k = z-5
    for n in range(16,28):
        charge, slack = charges(n,caps)
        count = 0
        for r,c in candidates(n,z+1,k):
            if r[5] < n-13+k:
                continue
            assert r[5:7] == (n-13+k,k)
            count += 1
            assert any(hm_room(r,c,charge,slack,i,min(i-1,k),repeated=True)<0
                       for i in range(2,n-12)), (r,c)
            for p in penalties:
                assert not hm_test(r,c,charge,slack,p), (r,c,p)
        print(z,n,count)

if __name__ == '__main__':
    verify(7)
    verify(8)

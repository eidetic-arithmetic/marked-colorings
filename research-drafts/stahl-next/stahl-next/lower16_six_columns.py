"""Profiles without marked HM, and the two shadow maxima for three columns."""
from math import comb
from lower16_unit_profiles import rows, J, H, B, D

if not __debug__:
    raise RuntimeError("Enable assertions")


def shadow(a,k=6):
    if not a:
        return 0
    if k == 2:
        return 1
    n = k
    while comb(n+1,k) <= a:
        n += 1
    return comb(n,k-2)+shadow(a-comb(n,k),k-1)


def profiles():
    for j,r,k,h,a,margin in rows(6,6):
        if k or margin < 0:
            continue
        for o in range(a,r+1):
            for t in range(13-j-o+1):
                d = 13-j-o-t
                for i in range(o+1):
                    m = 16-i
                    R = (m-9)*comb(m-1,4)-comb(m,5)+min(i,a)+12*max(0,i-a)
                    R -= j*J[i]+max(0,a-i)*H[i]+(o-max(i,a)+t)*B[i]+d*D[i]
                    if i == 0:
                        R -= {5:468,6:386,7:303,8:220 if r else 137}.get(j,137)
                    elif j <= 8:
                        R -= min(4,10-j)*[0,60,42,24][i]
                    if R < 0:
                        break
                else:
                    yield j,r,a,o,t


if __name__ == '__main__':
    maxima = [max(210+2*a-shadow(a) for a in range(b+1)) for b in (75,84)]
    print('shadow maxima',maxima)
    assert maxima == [234,252]
    data = list(profiles())
    print('j | ordinary count and least number of four-leaf assignments at marks')
    for j in sorted(set(r[0] for r in data)):
        print(j, {o:min(r[4] for r in data if r[0]==j and r[3]==o)
                  for o in sorted(set(r[3] for r in data if r[0]==j))})
    assert min(r[4] for r in data) == 3
    assert max(r[0] for r in data) == 9
    assert max(r[3] for r in data) == 2

"""Joint original and projected room test at sixteen. Integer arithmetic only."""
from math import comb
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions")

J = [429, 270, 157, 82]
H = [209, 125, 69, 34]
B = [292, 180, 103, 53]
D = [348, 215, 123, 63]


def rows(w, z):
    # j small, r surplus, k marked HM centers, h repeated, a ordinary HM.
    for j in range(5, w+8):
        L = 7+w-j
        for r in range(4):
            b = j+r-7
            if b < 1 or b > w or r > L:
                continue
            for k in range(z-4):
                for h in range(min(r, k, 3-k)+1):
                    for a in range(r-h+1):
                        u = k+h+a
                        if u > L:
                            continue
                        # d counts large classes of neither HM nor four-leaf type.
                        d = max(0, 2-b) if w > z else 0
                        if z == 5:
                            d = max(d, L-r)
                        if z == 6 and k:
                            d = max(d, L-r-2)
                        if d > L-u:
                            continue
                        margins = []
                        for i in range(a+h+1):
                            m = 16-i
                            c = max(0, i-a)
                            room = (m-9)*comb(m-1, 4)-comb(m, 5)+i+c
                            room -= j*J[i]+(u-i-c)*H[i]+(L-u-d)*B[i]+d*D[i]
                            if k == 2 and c:
                                room -= 1+comb(m-6, 3)
                            if i == 0:
                                cost = {5:468, 6:386, 7:303, 8:220 if r else 137}.get(j,137)
                            else:
                                cost = max(0, min(4, 10-j))*[0,60,42,24][i]
                                if j >= 9:
                                    cost = 0
                            margins.append(room-cost)
                        yield j, r, k, h, a, min(margins)


if __name__ == '__main__':
    for w, z in [(6,5),(7,6),(5,5),(6,6),(7,7)]:
        data = list(rows(w,z))
        maxima = {t:max(r[-1] for r in data if r[0] == t)
                  for t in sorted({r[0] for r in data})}
        survivors = [r[:-1] for r in data if r[-1] >= 0]
        print((w,z), maxima, dict(sorted(Counter(t[0] for t in survivors).items())))
        if w != z:
            assert not survivors
        if w == z == 7:
            print('Seven units (j,r,k,h,a)', survivors)

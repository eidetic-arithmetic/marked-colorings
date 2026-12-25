"""Refine the four-profile replay with surviving exceptions and mixed traces."""
from four_profiles27 import candidates, charges, caps, hm_room, hm_test, long_gap, nonpair, triangle, comb
from deletion_prices import MIXED


def escapes(u, q, a, d, c, room, m):
    need = max(0, q-3)
    gap = comb(m-1, 4)-triangle(m)-nonpair(m)
    units = room//long_gap(m)
    for four in range(min(a, units)+1):
        for triple in range(min(d, (units-four)//2)+1):
            for extra in range(min(d-triple, units-four-2*triple)+1):
                cheap = max(0, q-(room-(four+extra+2*triple)*long_gap(m))//gap)
                # Select all but three. Sort after replacing each chosen
                # class by a full star and pricing its exceptions.
                left = q-cheap
                if left <= 2:
                    size = max(10, 9+left)
                    raw = (u+2*(d+a+c-four-triple)+extra+3*cheap
                           +(size-4)*four+(size-3)*triple)
                    if raw < (126,126,85)[left]:
                        continue
                if cheap < need:
                    return True
                prices = [2]*(d+a+c-four-triple-extra)+[3]*(extra+cheap)+[4]*four+[5]*triple
                if u+sum(sorted(prices)[:a+d+c+q-3]) < 42:
                    continue
                cost = u+2*(d+a+c-four-triple)+extra+3*need
                limits = MIXED.get((0, triple), ())
                if four >= len(limits) or cost > limits[four]:
                    return True
    return False


def top(z, k, u, n=27):
    ch, sl = charges(n, caps)
    survivors = []
    for r, c in candidates(n, z, k):
        j, d, a, count, l, f = r[2:]
        if (count, l) != (u, k) or f+k > {6: 2 if n>=17 else 6, 7: 4 if k else 7, 8: 8}[z]:
            continue
        U = u-k
        assert any(hm_room(r,c,ch,sl,i,min(i-1,k),repeated=True)<0 for i in range(2,U+1))
        penalties = {0:[(0,)], 1:[(0,), (0,0)], 2:[(0,), (0,int(z==7))] +
                     ([(0,0,0)] if z==8 else []), 3:[(0,), (0,0), (0,1,1)]}
        for pen in penalties[k]:
            if not hm_test(r,c,ch,sl,pen):
                continue
            h = len(pen)-1
            m = n-U
            room = hm_room(r,c,ch,sl,U,h,pen[-1])
            # U-h ordinary centers. Each surviving distinct exception costs
            # five incidences. Split copies account for at most one extra each.
            degree = 4*m - (5 if h else 0)
            splits = 0 if z==6 and k else min(4,comb(z-k,5))
            if h:
                splits = min(3,splits)
            room -= max(0,U-h-splits-degree//5)
            if room >= 0 and escapes(u,j-c,a,d,c,room,m):
                survivors.append((r,c,h,room))
    return survivors


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    for z, k, u in [(6,0,14),(6,1,15),(7,0,13),(7,1,15),(7,2,15),(8,0,13),(8,1,14),(8,2,16),(8,3,17)]:
        rows = top(z,k,u)
        print(z,k,u,len(rows),sorted({h for r,c,h,l in rows}))
        if (z,k) in {(6,0),(7,1),(8,0)}:
            assert not rows
        if (z,k)==(8,2):
            assert all(h==k for r,c,h,room in rows)
            assert all(r[-1]>=4 or (r[2:5]==(4,3,3) and r[-1]==3 and c==0 and room<=33)
                       for r,c,h,room in rows)
        if (z,k)==(8,3):
            assert all(r[2:5] in {(4,0,5),(4,1,4)} and r[-1]>=4 and c==0 and room<=44
                       for r,c,h,room in rows)

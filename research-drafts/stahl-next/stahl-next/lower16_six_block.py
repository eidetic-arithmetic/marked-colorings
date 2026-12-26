"""Six marked points with a common HM center. Run with Python 3.10+."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
from lower16_unit_profiles import rows, J, H, B, D

sys.path.insert(0, str(Path(__file__).resolve().parent / 'trace-audit'))
from selection import nxt, trycase

if not __debug__:
    raise RuntimeError("Enable assertions")


def orientation():
    front = [[]]
    for _ in range(4):
        front = nxt(front)
    assert len(front) == 93
    tests = 0
    bad = Counter()
    for L in front:
        for p in range(1, 16):
            flex = [T for i,T in enumerate(L) if p >> i & 1]
            U = set.union(*flex)
            fixed = {i:-1 for i in range(4) if not (p >> i & 1)}
            for size in range(len(U)+1):
                for d in combinations(U, size):
                    if any(len(T.intersection(d)) > 1 for T in flex):
                        continue
                    tests += 1
                    # 1 in slot three asks for q = 4-1. Actual debts are in slot four.
                    if not trycase(L, p, 1, dict.fromkeys(d, 1), fixed):
                        bad[len(flex)] += 1
                        assert len(flex) in (2, 4)
                        if len(flex) == 4:
                            assert all(sum(bool(T & S) for S in flex) == 2 for T in flex)
    print('four choices', tests, dict(bad))
    assert (tests, bad) == (17042, {2:1, 4:1})


def profiles():
    for j,r,k,h,a,margin in rows(6,6):
        if k != 1 or h or margin < 0:
            continue
        for o in range(a,r+1):
            for t in range(2):
                l = 13-j-o-t
                if not 1 <= l <= 4 or r > o+t:
                    continue
                for c in range(1+int(l in (2,3))):
                    for e in range(t+1):
                        if r < o+e:
                            continue
                        # Ordinary deletions, HM first, then four leaves, then others.
                        for f in range(o-a+1):
                            types = [(H,1)]*a+[(B,11)]*f+[(D,12)]*(o-a-f)
                            room = []
                            for i in range(o+1):
                                R = [5187,3003,1573,693][i]
                                R += sum(loss for _,loss in types[:i])
                                R -= sum(bill[i] for bill,_ in types[i:])
                                R -= j*J[i]+H[i]+(c+e)*B[i]+(t-e)*D[i]
                                R -= (l-1-c)*[375,235,137,72][i]
                                room.append(R)
                                if not i:
                                    cost = {5:468,6:386,7:303,8:220 if r else 137}.get(j,137)
                                else:
                                    cost = min(4,10-j)*[0,60,42,24][i] if j <= 8 else 0
                                if R < cost:
                                    break
                            else:
                                yield j,r,o,t,l,c,e,a,f,room


if __name__ == '__main__':
    orientation()
    groups = {}
    for j,r,o,t,l,c,e,a,f,R in profiles():
        assert 1 <= r <= 3 and 0 <= o <= 2
        failures = (1+(R[0]-137)//83 if o == 0 else R[o]//[0,60,42][o])
        good = 6-o-failures
        if r == 1 and good < 5:
            assert good >= 3 and o == 1 and failures == 1 and R[1] <= 64
        if r == 2:
            assert good >= 3
        if r == 3:
            assert good >= 1
        groups.setdefault((j,r,o),[]).append((R[o],good))
    assert groups
    print('j r o | count, max room, min candidates')
    for k,v in sorted(groups.items()):
        print(*k, '|', len(v),max(x for x,_ in v),min(y for _,y in v))

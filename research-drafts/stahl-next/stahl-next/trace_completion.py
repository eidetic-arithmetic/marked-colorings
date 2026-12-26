"""Exact checks for Trace-Completion.md. Python 3.10+, standard library."""
from fractions import Fraction as F
from itertools import combinations as choose, combinations_with_replacement as multisets
from math import comb as C
from collections import Counter

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def positive_lists():
    assert 329*(11*6-39)-4*(198+330*6) == 171
    assert 329*11 > 4*330
    for t in range(2,6):
        assert 4*(330-C(12-t,5-t)) >= 329*(t-1)
    tails = []
    for n in range(1848//210+1):
        for row in multisets(range(2,6),n):
            if sum(row)-n<17 or sum(330-C(12-t,5-t) for t in row)>1848:
                continue
            assert n>=5
            tails.append(row[-5:])
    small = sorted({v for v in tails if not any(u!=v and
                    all(a<=b for a,b in zip(u,v)) for u in tails)})
    assert small == [(2,4,5,5,5),(3,3,5,5,5),(3,4,4,5,5),(4,4,4,4,5)]
    print("five excess restrictions:",len(tails),small)


def retention(edges, size):
    n = 6-edges
    return max(F(2**k*C(n,k), C(2*n,k))
               for k in range(size-edges,size+1) if k<=2*n)


def completions():
    assert [(retention(j,5),retention(j,4)) for j in range(4)] == [
        (F(8,33),F(16,33)),(F(8,21),F(2,3)),(F(4,7),F(6,7)),(F(4,5),F(1))]
    # s genuine traces, b triples, e distinct witnessing edges, q pencils.
    maxima = []
    for s in range(4):
        vals = []
        for b in range(s+1):
            for e in (range(1,s+1) if s else [0]):
                for q in range(5-s):
                    h = 2*b + 4*(4-s)-3*q
                    cost = h*retention(e,5)+4*q*retention(e,4)
                    if (s,b,e,q)==(2,2,2,2):
                        cost -= 4*(F(6,7)-F(4,7))
                    if s==0:
                        cost = 36*retention(0,5)
                    assert cost<10,(s,b,e,q,cost)
                    vals.append(cost)
        maxima.append(max(vals))
    print("completion ceilings:",*[str(v) for v in maxima])


def edges(row):
    return [frozenset(t) for t in choose(row,2)]


def three_triples():
    # Nine labels suffice for any three triples. No sorting or cell pruning.
    A = frozenset(range(3))
    triples = [frozenset(t) for t in choose(range(9),3)]
    count = 0
    for B in triples:
        for D in triples:
            assert any((x==y or not x&y) and (x==z or not x&z) and
                       (y==z or not y&z) for x in edges(A)
                       for y in edges(B) for z in edges(D))
            count += 1
    # Fix the first triple but allow every labelled second triple and pencil.
    # For distinct witness edges at least one of the two pencils can be
    # required to be hit or to leave three or more free vertices.
    checks = 0
    for b in choose(range(12),3):
        B = frozenset(b)
        options = [(x,y) for x in edges(A) for y in edges(B) if x==y or not x&y]
        for q in choose(range(12),4):
            Q = frozenset(q)
            assert any(x==y or x<=Q or y<=Q or len(Q-(x|y))>=3 for x,y in options)
            checks += 1
    print("labelled triple tests:",count,"two triples with a pencil:",checks)


def nine():
    J,H,B = (429,270,157,82),(209,125,69,34),(292,180,103,53)
    def room(j,U,k=4,c=None):
        if c is None:
            c=U
        m=16-U
        return ((m-9)*C(m-1,4)-C(m,5)+U+c-j*J[U]
                -(k-c)*H[U]-(16-j-k-U)*B[U])
    # Deleting a repeated excess HM center including a possible companion.
    assert 5*1001-3003+3-4*270-4*125-5*180 < 0
    for j in range(4,17):
        for U in range(4):
            if j+U>16:
                continue
            for k in range(min(4,16-j-U)+1):
                for c in range(min(k,U)+1):
                    r = min(room(j,U,k,c)-57*int(U==2 and c==2 and k==4),
                            room(j,0,k)+83*U)
                    if j>=7:
                        assert r<0
                    else:
                        # Re-evaluate on the ground used in the argument.
                        if j==4 and U==1:
                            assert room(j,0,k)+83*U<4*97
                        else:
                            price = (97 if j<=5 else 26,60,42,24)[U]
                            assert room(j,U,k,c)-57*int(U==2 and c==2 and k==4)<4*price
    print("mass nine formal ceilings:",[[room(j,u) for u in range(4)] for j in range(4,9)])


def two_lists():
    # Comparison only. The allowances are the cited matching lemmas.
    table = {"": [41,36,30,25,18,13], "P": [26,21,15,9,7,2],
             "T": [33,28,21,15,11,7], "PP": [17,12,7],
             "PT": [17,12,7], "TT": [23,16,11]}
    options = [("",11,0), ("",0,2), ("P",1,0), ("T",2,0)]
    for k in (1,2):
        for row in multisets(options,k):
            t = "".join(sorted(x[0] for x in row))
            for q in range(5-k):
                h = 4*(4-k)-3*q+sum(x[1] for x in row)
                bases = q+sum(x[2] for x in row)
                if bases==6:
                    bases -= 1
                    h += 8
                assert h<=table[t][bases], (row,q)
    for a,h in [("",22),("P",2)]:
        assert h+6<=table[a][0]
        for t,c,q in options:
            if t!="P":
                assert h+c+4<=table[a+t][q]


def unpaid():
    # Unit points, any simple family on up to six of them. Stop at first
    # forbidden single intersection. Check the equality case too.
    ans = []
    for n in range(7):
        rows = [set(t) for t in choose(range(n),3)]
        counts = Counter()
        def visit(start,chosen):
            counts[len(chosen)]+=1
            assert len(chosen)<=n
            if n and len(chosen)==n:
                assert n==4 and len(chosen)==4
            for i in range(start,len(rows)):
                if all(len(rows[i]&t)!=1 for t in chosen):
                    visit(i+1, chosen+[rows[i]])
        visit(0,[])
        ans.append(max(counts))
    print("maximum flexible triples on 0 through 6 remaining units:",ans)
    # Capacity after deleting the three excess centers, padded if necessary.
    assert 8*82+4*24>693+5*10
    assert 7*82+4*24==670
    assert 670+2*53>693+3*10
    assert 670+63==693+4*10
    assert 5187-7*429-6*292-428==4
    assert 4*402+348>5187-7*429-428
    assert 3003+1-7*270-5*180-240==-26
    assert 1573+2-7*157-69-3*103-168==-70
    assert 4<27 and 4<40 and 4<97
    assert 4*715-2002+60==918<5*157+4*42


if __name__=="__main__":
    positive_lists()
    completions()
    three_triples()
    nine()
    two_lists()
    unpaid()

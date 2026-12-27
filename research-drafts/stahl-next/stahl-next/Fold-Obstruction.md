# The square test alone does not iterate a complete fold

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Weighted complete fold](Median-Folds.md#a-complete-fold-on-the-remaining-weighted-layer)

## A weighted local obstruction

There is a weighted binary list on the three-sets of six points
of edge cost at most three, with $V\le5$ on **all** squares
of disjoint exchanges, for which the complete fold using
independent exponential priorities and independent fair bits
gives $V=41/8>5$ on a remaining square. Here $V$ is half the
sum of distances to a median. Distance and $V$ in the output
are computed by including the seed and the old bit as indices
of weighted names. Thus the two input inequalities of the
[weighted result](Median-Folds.md#a-complete-fold-on-the-remaining-weighted-layer)
do not propagate by that rule to a second complete fold.

This is a local example. It does not impose opposition at
complements or show that the table occurs after reversible
folds of an original antipodal palette.

## Data and calculation

Use six-bit masks for three-sets. In increasing mask order
take the rows in the check below. Each digit $d\in\{0,1,2\}$
means the two threshold bits $[d\ge1],[d=2]$ of weight
$1/2$ each. The first two columns only use 0 and 2, and
are treated as one bit of weight one apiece.

Fold the pair of points of weights 16 and 32, designating
the first column at the former and the second at the latter.
On the four fibers based at $21,22,25,26$ the other ends
are obtained by adding 16. The second designation has a
changing error on all four fibers, and the first only on
the last one. Thus with probability $1/2$ the same side
is chosen on all four, using a common fair bit. With
probability $1/2$ the first three use a common fair bit
and the last a separate one. Write a mask of four bits
for the chosen sides in order, using one for the end 16
higher. The masks $0,15,8,7$ have probabilities
$3/8,3/8,1/8,1/8$. The resulting values of $4V$ for the
remaining columns are $18,20,24,26$, giving the claim.

Here is a direct check, also verifying the initial bounds.
For four integer digits the sum of the upper two minus the
sum of the lower two equals $4V$ of their half-weight
threshold bits.

~~~python
from itertools import combinations

rows = """000122201 000100212 000101222 000112200 002212212
200222222 202222200 202200222 002200200 002212212
000012201 000022022 000222000 000000222 000000000
000012201 000101222 000112200 000122201 000100212"""
X = [x for x in range(64) if x.bit_count() == 3]
f = dict(zip(X, [list(map(int, r)) for r in rows.split()], strict=True))
def d(x, y):
    return (x ^ y).bit_count()

def four_V(sets, skip=0):
    return sum(c+d-a-b for a,b,c,d in
               map(sorted, zip(*(f[x][skip:] for x in sets))))

edges = [(x,y) for x,y in combinations(X, 2) if d(x,y)==2]
squares = [g for g in combinations(X,4)
           if g[0]^g[1]^g[2]^g[3] == 0 and
           sorted(d(x,y) for x,y in combinations(g,2)) == [2]*4+[4]*2]
assert len(edges)==90 and len(squares)==90
assert max(sum(abs(a-b) for a,b in zip(f[x],f[y])) for x,y in edges)==6
assert max(map(four_V, squares))==20
def cost(mask):
    return four_V([x+16*(mask>>j&1) for j,x in
                   enumerate([21,22,25,26])], 2)
assert list(map(cost, [0,15,8,7])) == [18,20,24,26]
~~~

# Localizing the asymmetric sphere correction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Formula for any collection in the parity test

Fix a three-name list and a collection $Z$ to which the
[directed formula](sphere-parity.md#a-cochain-on-the-octahedron)
applies. Let $s$ consist of unordered disjoint triple pairs
occurring on opposite sides an odd number of times. These
are [deficient on both sides](sphere-parity.md#the-directed-coefficient)
for the full collection at this list. Use the ordinary order
of the chain construction. Write $u_6(D,E)$ for alternation
starting in $D$, and $A_8(X,Y)$ for alternation in either
direction. Then the contribution is
$$
 \boxed{\displaystyle
   \sum_{XY\in Z} A_8(X,Y)
     +\sum_{DE\in s}\big(h(D,E)+u_6(D,E)\big).}
$$
Both sums are unordered. The correction is symmetric by
$h(D,E)+h(E,D)=A_6(D,E)$. Indeed summing $u_6(D,E)$ over
$D\subset X$ gives alternation of $X,E$ by
[end deletion](rainbow-pairs.md#signed-faces-and-alternating-words),
since only a deletion in $X$ can work. Summing that over
$E\subset Y$ gives $A_8(X,Y)$, this time by applying end
deletion to the seven-letter word starting in $X$. These
identities turn the ordered formula into the display.

## Exactly which defects occur in the abstract chain problem?

On a ground of at least $2r+1$ points take unordered pairs
of disjoint $r$-sets with coefficients modulo two, $r\ge2$.
Call such a chain $s$ a cycle in each side if, fixing one
side and an $(r-1)$-set on the other, the number of extensions
is even. Define $\Delta$ on pairs of disjoint $(r+1)$-sets
by summing all pairs obtained by deleting one point per side.

Then $s=\Delta Z$ for some chain $Z$ **if and only if**

1. $s$ is a cycle in each side,
2. an even number of its pairs alternate in one fixed order.

In that case the second condition holds in every order.
Moreover $Z$ can be chosen on the support of $s$ alone.
This statement concerns abstract chains. No coloring or
palette constraints are imposed on the preimage.

Necessity follows by double deletion for the first condition.
For the second, fix an $r$-subset of the first side of a
generator of $Z$. Among the $r+1$ points of the opposite side
there are zero or two alternating choices, according as they
miss a cyclic gap or occupy all $r$ gaps.

### Filling ordered cycles

Use the [ordered deletion operators](sphere-stars.md#an-ordered-calculation)
$d,e$ on disjoint sets. On at least $a+b+2$ points, every
$z\in C_{a,b}$ killed by both $d,e$ has the form $de t$.
Indeed choose $d w_0=z$ by exactness, then $d w_i=e w_{i-1}$
through $i=b$, where $w_i\in C_{a+1+i,b-i}$. The right sides
are $d$-cycles by commutation, starting with $ez=0$.
Now $e w_b=0$. Set $t_{b+1}=0$ and successively solve
$e t_i=w_i+d t_{i+1}$ down to $i=0$. Each right side is
an $e$-cycle, and even at $w_b$ the opposite simplex has a
vertex. Thus $z=de t_0$.

### Eliminating to an odd graph

On at least $2r+2$ points strip a point $v$ from the pairs
involving it, putting its side first. The ordered chain on
the remaining ground has sizes $r-1,r$ and is a cycle in
both sides. Fill it as above and put $v$ back on the first
side of the filling. Applying $\Delta$ gives precisely the
terms involving $v$ plus terms off $v$. Add this boundary
and continue on one fewer point.

On $2r+1$ points all coefficients must be identical. Indeed,
fixing one side, exchanging one point of the other side
preserves the coefficient by the cycle condition, since there
are just two extensions. Thus all edges incident to each
vertex of $KG(2r+1,r)$ agree, and the graph is connected
by two-step paths for single exchanges. The all-one chain
has $2r+1$ alternating pairs, one per omitted point. It is
excluded by the parity condition. This proves sufficiency.
On at most $2r$ support points the cycle condition alone
forces zero, since a prescribed deletion has at most one
completion. Applying the proof just on the support gives
the last assertion.

## Consequences at five marks

A nonzero $s$ requires **at least eight ordinary points**.
On exactly eight its unique possible filling up to adding
all 35 splits is an arbitrary collection of complementary
four-set pairs with the prescribed exchange differences.
Indeed for any two triples the two completions differ by
one exchange. Thus one can recover a filling by propagating
bits from one chosen split.

More generally choose any localized filling $Z_0$ of $s$.
Then $Z+Z_0$ has [the star decomposition](sphere-stars.md#theorem).
The original contribution is its invariant bit plus the
displayed formula evaluated with $Z_0$ in the first sum
and the original correction in the second. This separates
the symmetric term from a calculation using only the points
in the defect. The missing implication is that the palettes
force those two bits to agree. The filling need not consist
of rainbow pairs, so a mixed-site restriction on actual
rainbow pairs cannot simply be imposed on its terms.

## Small checks

Run `python3 -B sphere_chains.py` for an independent matrix
check of the two dimension identities at side sizes three
and four on $2r$ through $2r+3$ points. The
[checker](sphere_chains.py) also verifies the ordered
alternation identity on all 70 ordered splits of eight points.
At side size four the image ranks are 34, 189, 650 and 1749.

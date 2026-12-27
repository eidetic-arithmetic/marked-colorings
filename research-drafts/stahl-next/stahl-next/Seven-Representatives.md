# Varying one of eight odd representatives

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A common quadratic on fourteen sections

Index eight odd blocks of points by $\mathbb F_2^3$. Take one
point of each block as its representative, and match all other
points in pairs within blocks. Write $P$ for an affine plane of the
index space, so $P$ has four members. In row $P$ take the four
representatives with indices in $P$, and on all pairs take a
transversal. Varying the representatives and transversals fills
the section with counts rounded up in $P$ and down elsewhere.

Suppose $h$ is antipodal and agrees on these fourteen sections
with **one** quadratic in point indicators over $\mathbb F_2$.
Colors elsewhere are arbitrary subject to antipodality. For
any such choice of representatives and matching the resulting
transversal polynomials have a common polar graph $V$, with
edges for their quadratic terms. Count each component with
edges and each isolated vertex whose flip changes color on at
least one row.

**Theorem.** If some choice has at most two counted components,
there is a one-change geodesic to a complement. In particular
connectedness alone suffices, with no condition on the degrees
or linear terms.

This includes the case of
[three linear factors](Cubic-Paths.md#three-linear-factors-on-the-whole-layer)
where all eight coefficient vectors have odd multiplicity.
In fact the sum of the vectors in each affine plane is zero.
Thus on all fourteen sections the factors have the same values,
leaving a common quadratic. One can also use the theorem for
any number of factors when the coefficient vectors form eight
odd classes indexed by an affine three-space.

## The component sums

Write $P=P_{a,t}=\{v:a\cdot v=t\}$, with $0\ne a\in\mathbb
F_2^3$ and $t\in\mathbb F_2$. An opposite pair of planes has
the same $a$. In the transversal polynomial for this row let
$b_P$ be the vector of linear coefficients. For every component
$C$ define
$$
                p_C(a)= |E(C)|+\sum_{i\in C}(b_P)_i .
$$
This is an affine function of $a$. Indeed each linear coefficient
is affine in the indicators of the eight representatives, hence
in $(a,t)$. Complementation of all points gives
$b_{P^c}=b_P+V\mathbf1$, so the component sums are independent
of $t$. Use these same affine formulas at $a=0$ for convenience.

Call a component Eulerian if all its degrees are even. There
$p_C$ is the complement difference on the component, with all
other choices fixed. All uncounted components have $p_C=0$
identically. By the [eight-point result](Eight-Point-Roots.md#applying-two-orders)
we are done if two distinct nonzero vectors $a,a'$ give
the same vector of component sums with all Eulerian entries zero.
Indeed the corresponding planes meet in two points.

## Rematching with a representative

Choose a configuration minimizing the number of counted
components, then the number of counted Eulerian components.
Let $C$ be a counted Eulerian component. Pick $i=uv$ in $C$
so $C-i$ remains connected if nonempty, and take the representative
$w$ of its block. Consider the two alternatives $uw$ with
representative $v$, and $vw$ with representative $u$.

The rest of the graph is unchanged. The adjacency rows of
$uv,uw,vw$ toward the rest sum to zero, by the quadratic formula.
If $C-i$ is nonempty at least one alternative attaches to it.
Consider any such alternative, or either one when $C-i$ is empty.
It cannot also touch another counted component. Otherwise the
count would drop. Indeed no uncounted isolate can become counted
except by joining the new component, since a common selection
in the triple for the two pairings exists in every row.
This common selection also keeps all component sums unchanged
on untouched components, by comparing complement differences
for Eulerian components or, in general, comparing the full
polynomials in those components with all other variables fixed.

The replacement component must still be counted and Eulerian
by the two minimizations. In particular it cannot contain a
formerly uncounted isolate, which would have degree one. When
$C-i$ is nonempty the new adjacency row is therefore exactly
the old row, by the even degrees on the remaining vertices.
The other replacement gives a new isolate and leaves $C-i$
connected with an odd-degree vertex. Name the retained pair
$uw$ and the new isolate $vw$.

Write $p,p'$ for the two sums on $C$ with pairs $uv,uw$.
The new isolate has sum $p+p'$. Indeed with $w$ omitted in
the original row, the two component complement comparisons
can start with $u$ selected and end with $v,w$ respectively,
with all other terminal choices the same. With $w$ selected,
start instead at $vw$ and end at $uw,uv$ respectively. In
each case summing the comparisons gives exactly the difference
between the two choices on the new isolate. This argument also
applies to an originally isolated $C$, when both replacements
stay isolated.

In particular **$p'\ne p$**. If equal, the new isolate
would be uncounted and either the first minimum or the second
would decrease.

## Seven representatives in common

Here is an extension of the
[incompatible corrections](Eight-Point-Roots.md#two-incompatible-corrections).
Consider two choices of representatives differing only at one
index, replacing $w$ by $v$. They use the same matching elsewhere,
with $uv$ replaced by $uw$ and the choices in those pairs identified
by fixing $u$. Assume that for two planes with **different** $a$
there are monochromatic crossings of their respective matching
cubes starting from the same bit vector.

**These two crossings give a one-change geodesic.** Indeed, under
failure we have two monotone corrections on the eight-point rows
at the two starts, as in the eight-point proof. Each lives on
a different eight-set but they share seven representatives.
We can assume that the choice on the changed pair is $v$ in the
first crossing and $w$ in the second, by reversing both monochromatic
crossings if necessary. Thus the two domains overlap on all choices
of **three** of the seven common representatives, with both $v,w$
present and $u$ absent. The two correction formulas on this overlap
use exactly the same actual colors.

Write $R,S$ for the two index planes. Each of the four membership
types in $R,S$ occurs twice among the eight indices. Choose one
common representative of each type $11,10,01,00$, calling them
$i,j,k,l$ respectively. Among the remaining three common
representatives all types are different. Thus we can choose two
of them so that on the triple $X$ consisting of these two and $i$,
the two corrections differ. Indeed, their sum modulo two is a
constant plus the parity of the triple in the symmetric difference
of $R,S$, and either parity can be arranged.

Form $Y=X-i+j$, $W=X-i+k$, $Z=X-i+l$. The first correction
is nondecreasing on
$$
                      X\to W,\quad X\to Z,\quad Y\to Z,
$$
and the second on
$$
                      X\to Y,\quad X\to Z,\quad W\to Z.
$$
The corrections agree at $Y,W$ and differ at $Z$ by the same
parity calculation. Whichever correction is one at $X$ forces
both to be one at $Z$, directly and via $W$ or $Y$. This proves
the extension.

## Resolving the two component sums

Among the configurations attaining the two minima, further minimize
the number of Eulerian components with sum identically one. This
number is zero. Otherwise use the retained replacement above in
such a component. This preserves the first two minima and changes
the sum, so the third number decreases.

If there are no counted Eulerian components, the seven nonzero
vectors $a$ have at most four images under the component sums,
so we are done. With one counted Eulerian component, its sum is
not identically one. Its zero set has at least three nonzero
points, with at most one further bit to match.

Let the two counted components be Eulerian with sums $p,q$.
If there are two nonzero common zeros we are done. Since neither
sum is identically one, the only possibilities left are

1. two nonconstant affine functions with $p+q=1$, or
2. two independent homogeneous linear functions.

Indeed an affine line not through zero contains two nonzero
points, and a plane has at least three.

Use the retained replacement on the component of $p$. In the
new configuration the sums are $p',q$, still with two counted
Eulerian components, and $p'\ne p$.

In case 1 choose the component of $p$ so that **$q$ is not
homogeneous**. If $p'$ is not identically one, neither remaining
case is possible for $p',q$, since $p'=1+q$ would equal $p$.
If $p'$ is identically one, take the third pairing. The new
isolate has sum $p+p'=q$. The other old component still has
sum $q$, and there is at most one additional component with
edges from the split, which has an odd-degree vertex. Two
nonzero points with $q=0$ agree on the one remaining sum,
giving the eight-point result. This rules out case 1 at any
configuration attaining the first two minima.

In case 2 suppose first that $p'$ is not identically one.
Only case 2 can remain for $p',q$. If the nonzero common zeros
of $p,q$ and $p',q$ differ, use
[the common order theorem](Common-Orders.md#the-theorem) with these
two rows and the same polar graph before and after replacement.
All component sums are zero in both rows. We obtain the common
starting bits for the seven-representative result.

If the common zero is unchanged, then $p'=p+q$. In fact both
pairs of linear forms span the annihilator of that common zero,
and $p'$ is neither $p$ nor $q$. Now take the third pairing.
Its new isolate has sum $p+p'=q$, so the argument for the split
in case 1 applies.

## A split with one extra sum

It remains to treat case 2 when $p'$ is identically one. Take
the third pairing, with new isolate $vw$ of sum $1+p$. There
are two vectors $a_1,a_2$ satisfying $p=1,q=0$, both nonzero.
If the component $C-i$ is empty or its sum agrees at these two
vectors, the eight-point result applies as before.

Otherwise take the old configuration on $uv$, at the nonzero
common zero $a_0$ of $p,q$. Hold the choice on $uv$ fixed at $v$.
On the pairs other than $i$, the polar graph now agrees with
the one for the third pairing with $vw$ held fixed at $v$.
The component $C-i$ has an odd-degree vertex and some sum
on the old restriction. One of $a_1,a_2$ gives this same sum
on the new restriction. All other component sums are zero in
both rows.

Thus the common order theorem again gives monochromatic routes
from the same bits on the remaining pairs. Append the flip of
$uv$ and of $vw$ respectively. Each preserves color, since the
respective full complement differences are zero. For the old
row this follows from $p=q=0$. For the new row, the held bit
is isolated with difference $1+p=0$. These two routes, with
the choices on the changed pairs identified by fixing $v$,
give the seven-representative contradiction. This proves the
theorem.

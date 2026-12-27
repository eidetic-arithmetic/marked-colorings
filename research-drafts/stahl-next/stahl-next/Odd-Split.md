# One split of the ground suffices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp loss on a single layer

Split twelve points into odd blocks $U,T$ of sizes $2s+1,2r+1$
with $s+r=5$ and $s\ge r\ge1$. Put arbitrary nonnegative
integer weights of mass $W$ on $U$ and none on $T$.
On just the five-sets taking $s$ points of $U$ and $r$ of $T$,
the minimum loss of $W+2$ intersecting colors against demand
$1+e(S)$ is **90**.

Consequently $W+3$ colors lose at least 90 incidences on the
whole ground whenever one color has **no members on this layer**.
In particular for zero marks this proves the bound for a
subfamily of any odd-block strict majority. Blocks of size one
give at least 100 after deleting the center by the
[eleven-point theorem](Eleven-Sharp.md#theorem). The remaining
nonempty possibilities have size three, five, seven or nine, and
either side of our split is allowed.

## A random embedding

Here is the general reduction. With the same conventions for
any $s\ge r\ge1$, suppose a palette of $b$ intersecting families
on the $s$-sets of $U$ must lose at least $D$ against a prescribed
demand $d(A)$. On the $(s,r)$ layer of $U,T$, for the same
palette size and demand $d(A)$ at $A+B$, the minimum loss is
at least
$$
                       \binom{2r+1}r D.
$$
If $D$ is sharp then this bound is sharp as well, by copying
every membership at $A$ to all choices of $B$.

Use a disjointness-preserving map from the $s$-sets of $U$ to the
$r$-sets of $T$. For completeness, reduce the rank by one at a
time, deleting two points. A set containing one of the deleted
points keeps its remaining part. A set containing neither drops
its least point. A set containing both adds the least ordinary
point outside it. The only possible new intersection for disjoint
sets involves an added point. If present in the opposite set,
that point was its least element and was dropped. After all the
steps identify the remaining points with $T$.

Postcompose this map with a uniformly random permutation of $T$
to obtain $f$. Pull a color back at $A$ from $A+f(A)$. These
pullbacks are intersecting, so the selected sites lose at least
$D$. Each partner of each $A$ is equally likely, proving the
inequality by expectation.

At $s=4$ use the [marked nine-point theorem](marked-nine.md) to
obtain $3\cdot30=90$. At $s=3$ use the
[rank-three loss bound](robustness.md#projection-to-smaller-rank)
to obtain $10\cdot9=90$. Both smaller minima are sharp. On the
whole ground, add the weight stars and strict majorities on
disjoint blocks of sizes five, three and three for 90 total losses.

## Every equality solution factors

On either layer at twelve points, suppose the minimum **90** is
attained. Then for each $A$ in the larger block **each color
membership** at $A+B$ is independent of $B$. Every solution
comes from copying the weight stars and an unmarked equality pair
on the larger block. In particular it never exceeds the demand
at a site.

Indeed every disjointness-preserving map selects a coloring of
the smaller problem. For any fixed map, averaging over target
permutations gives the exact minimum. Every term must already equal
it. Thus the sum of losses on the graph of the map has the same
value for every such map.

For $s=4,r=1$ we can change the partner of any one four-set $A$
without changing any other partner. Choose distinct points $c,d$
of $A$ and use the first target point on sets containing $c$,
the second on sets containing $d$ but not $c$, and the third on
the remaining sets. Sets in the last group lie on seven points
and hence intersect. Switch $A$ from first to second. Every
disjoint site avoids both $c,d$, so the switch is legal. Relabel
the targets freely. This proves constancy of the losses.
Each pulled-back color has size 45, 51 or 56 by the
[nine-point classification](Nine-Inverse.md#equality-for-arbitrary-marks).
The switch changes a size by at most one, hence leaves every
membership unchanged.

For $s=3,r=2$, consider the $35\times10$ graph matrices of
the one-step reduction and its relabelings on the two grounds.
They span the space of matrices whose 35 row sums are all equal.
It has dimension $350-34=316$. Run `python3 -B odd_split.py`.
The [checker](odd_split.py) uses adjacent transpositions of the
seven source points and five target points. Starting with the
given reduction, every time a graph matrix increases the rank
modulo two, append all ten adjacent relabelings of that matrix to
the queue. Binary elimination finds 316 independent matrices,
giving the same lower bound over the reals by a nonzero minor.
Only the lower bound is needed from the queue.

Pairing the loss matrix with every graph matrix gives a constant.
Thus the pairing on their span is this constant times the common
row sum, by linearity. In particular it vanishes on the difference
of any two unit matrices in the same row. This proves constancy
along every row.

For color memberships use the same argument **modulo two**.
Each pulled-back color has size 13 or 15 by the seven-point
classification below. Thus its membership matrix pairs to one
modulo two with every graph matrix. It pairs to zero modulo two
with each difference of unit matrices in a row. Since entries
are zero or one, they are constant in each row.

Finally the constant colors on the large-block components are
intersecting. Two disjoint components in one color could be lifted
with disjoint partners in the other block. This proves the assertion.

## Equality on seven points

Any solution with $W+2$ colors and loss nine against $1+e(S)$
on the triples of seven points consists of the prescribed weight
stars and an unmarked equality pair. Indeed, a color contained
in a star at an unmarked point gives at least ten losses on the
ten complementary pairs off it. If no color lies in a star, the
Hilton–Milner bound gives loss at least
$$
  35+15W-13(W+2)=9+2W.
$$
Thus $W=0$ and the two colors have size 13 and no overlap. For
positive $W$ fill a star at a marked point, remove it and one
mark, and apply induction. The residual solution again has loss
nine and never exceeds demand at a site. Hence every removed
star membership was needed and the star was already full.

The unmarked equality pairs on seven points
consist either of two majorities on disjoint triples or of one
majority on a triple and one centered Hilton–Milner family on
the other four points as defining data. More explicitly, in the
second case take a disjoint triple $L$, with spare point $v$.
The second color takes $L$ itself and all triples containing
$v$ and meeting $L$.

Each size-13 family has one of these two forms by the
[Hilton–Milner equality cases](robustness.md#projection-to-smaller-rank).
The specified triples must be disjoint, since a common point
lets one complete a site in both colors. For two centered
families use both centers and the common point, adding another
point if the centers coincide. For one centered family and
one majority use the center, the common point and another
majority point, filling if necessary.

Two centered families with disjoint triples still share a site.
If a center belongs to the opposite triple, take both centers and
a point of the other triple. Otherwise both centers are the spare
point, and take it with a point of each triple. Likewise the center
against a majority cannot lie in the majority triple. This gives
the displayed choices, which do attain equality.

## Allowing an arbitrary extra color

Suppose $W+2$ of the $W+3$ colors attain loss 90 on the $(s,r)$
layer. Even if the remaining color is unrestricted, the total
loss on the two layers $(s,r)$ and $(s-1,r+1)$ is at least **90**.

For the unmarked pair on $U$, match each missed $s$-set $A$ to
a distinct disjoint $(s-1)$-set $Q$ blocked by both colors,
meaning that both colors have a member disjoint from $Q$.
At $s=4$ the [nine-point matching](Nine-Inverse.md#a-distinct-obstruction-for-every-miss)
does this. At $s=3$ use the classification above. Write $K,L$ for
the two triples with $K$ supporting the first majority, and $v$
for the spare point. Fix cycles $p,q$ of the two triples. For two
majorities the misses $\{a,b,v\}$ with $a\in K,b\in L$ match to
$\{p(a),q(b)\}$. With a centered second color the misses
$\{a\}\cup(L\setminus\{b\})$ match to $\{p(a),b\}$.
In both cases each matched pair contains just one point of
each triple, so each majority can avoid it. The centered family
can use $v$ and the two unused points of $L$.

For each partner $B$ in $T$ match $A+B$ to $Q+(T\setminus B)$
on the neighboring layer. Neither color of the unmarked pair
can use this second site, since its disjoint witness on $U$
lifts with $B$. At most $e(Q)$ of the weight stars can use it,
by the same argument for each center outside $Q$. If the extra
color repairs $A+B$, it too is forbidden on the second site.
This costs one distinct loss per repair. By factorization, the
first layer had precisely 90 single misses before repair, as
required.

In particular, a strict improvement on 90 would force **each**
color to occur at least twice on **every** such layer. Deleting
that color must leave at least 91 losses on the layer alone.

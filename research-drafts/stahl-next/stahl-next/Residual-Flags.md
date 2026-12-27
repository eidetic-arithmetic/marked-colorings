# A constant bound on the sum of the two first thresholds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Residual errors](Residual-Entropy.md#a-matched-cube-and-its-possible-errors) ·
[Two thresholds](Opposite-Slices.md#two-distances) ·
[Opposite faces](Two-Separated-Sets.md)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances),
uniformly in all weights, all orders and all monotone complementary
extensions,
$$
                          q+r\le n+11000 .                       \tag{1}
$$
Thus some negative excess occurs at distance at least $r-11000$.
The [entropy estimate](Residual-Entropy.md#result) gives a better
constant for smaller $q$.

Assume $m=n-q$, $h=r-m>11000$. Then $q\ge 2r-1$ by
the two-threshold bound. Set $d_0=11000$. We use the
$d_0$-skeleton of the matched $q$-cube from
[the error description](Residual-Entropy.md#a-matched-cube-and-its-possible-errors).
The antipode reverses the matched choices while leaving $K$
fixed. In particular two corners of opposite faces of dimension
at most $d_0$ have distance at least $q-d_0>n-r$. Their excess
is **strictly positive** by complementing one endpoint on the
whole ground.

## Error sets and the tests at opposite faces

Work first in the band $b\le p\le q-b$ of the error description,
where $b=\max(2,m)$. At a corner $x$, call the set of erroneous
names $T(x)$ and keep the four-name reading $H(x)$. A point
list contributes an error when its reading differs from point
membership. A name outside the endpoint difference contributes
an error when it disagrees with its common endpoint value.
The size $g(x)=|T(x)|$ is at most two. The following are all
the possible $H$ when $g>0$:
$$
\begin{array}{c|l}
 g & H\\ \hline
 1 & \varnothing,\ \{P_0,Q_0\},\ \{L\},\ \{R\},\ \{L,P_0,Q_0\},\ \{R,P_0,Q_0\}\\
 2 & \{P_0\},\ \{Q_0\},\ \{L,P_0\},\ \{R,Q_0\}.
\end{array}                                                     \tag{2}
$$
Indeed in the [selected-list orientation](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
with list errors, $L$ is lost and $|H\triangle\{L,P_0\}|=e+g$
for $e=1,2$. When $e=1$, $R$ is absent. When $e=2$, $R$ must be present:
otherwise test (3) from $Y$ on a cell containing an erroneous
selected list. The reverse changes from $Y$ would then meet
$T_{ij}$ both in $R$ and in an erroneous name. Include the reversal
interchanging $L,R$ and $P_0,Q_0$. With a single error outside
the lists and the four names, $e=f=3$, so $L,R$ are both absent
and $|H\triangle\{L,P_0\}|=2$.

A direction is marked at $x$ when one of its two lists has an
error. Recall [two facts about these marks](Residual-Entropy.md#few-directions-can-change-a-single-error).

* At an edge unmarked at both ends, both offsets are ordinary.
  If neither end has $g=0$, then each has one error and their
  erroneous names coincide.
* Vertices with $g=2$ have nonordinary offsets. Their two
  errors are on lists of two distinct directions, since they
  are on the same side of the matching, in different lists.

Let $F,-F$ be opposite faces in the band of dimension at most
$d_0$. Equal pairs $(H,T)$ cannot occur at corners $x\in F$
and $y\in -F$: their excess would be zero. There is a stronger
test for equal $(H,g)$ with $g>0$. Suppose every error at $x$
is on a point list. Then **at least one of the marked coordinates
at $x$ has the same bit at $y$**. Indeed, if every such coordinate
changes, each name in $T(x)\setminus T(y)$ costs one below
baseline, and each name in $T(y)\setminus T(x)$ adds at most one.
These two sets have equal size. Common errors make no difference,
again contradicting positive excess.

## Monotone counts on faces

For each of the ten rows of possibilities $(g,H)$ in (2) make
the following family of subsets of the free directions of $F$.
Use all corners of this type for which every error is on a list
of a free direction. Include the set of marked directions, of
size $g$, for each such corner. Take the maximum size of a
pairwise disjoint subfamily, truncated at
$$
                         k_1=10,\qquad k_2=24 .
$$
Write the resulting ten integers as $a(F)$. Each is nondecreasing
on nested faces, since every free direction remains free.
Their sum is at most $6\cdot10+4\cdot24=156$.

Consider nested faces $F\subseteq G$ satisfying
$$
                a(F)=a(G)=a(-F)=a(-G).
                                                               \tag{3}
$$
Call a type large when its count has reached the truncation.
We describe corners of $G$ using the coordinates free on $F$
and the additional coordinates free on $G$.

For each large type choose $k_g$ disjoint sets in the family
on $-F$, and one witnessing corner for each. The opposite-face
test on $G,-G$ shows that every corner of this type in $G$
must agree with each witnessing corner in at least one of
the indicated coordinates. For uniform bits on the free
directions of $F$ the probability is at most
$(1-2^{-g})^{k_g}$. Hence outside a set of assignments to
these old coordinates of measure at most
$$
                      6\cdot 2^{-10}+4(3/4)^{24}<0.01,
$$
**no** extension to $G$ has a large type.

For every other type any set of marks entirely on new directions,
accounting for all its errors, would increase the disjoint
subfamily count from $F$ to $G$, impossible. Thus a corner
of such a type with $g=1$ marks no new direction and one
with $g=2$ marks at most one new direction. This holds also
when a mark lies outside the free directions of $G$.

Suppose now $G$ contains no corner with $g=0$, and there are
at least three new directions. Fix one of the old assignments
avoiding large types. On the subcube of new directions each
vertex with nonordinary offset has every incident edge marked
at one end. Only vertices with nonordinary offset can mark any
new direction, and each marks at most one. Thus if there are
$N$ such vertices, there are at least $3N$ incidences to cover
and at most $2N$ covered, forcing $N=0$. On this whole subcube
all vertices now have the **same error set**, by the edge test.
Consequently the frequency of each error set on $G$ is at least
its frequency on $F$ minus $0.01$.

## A frequent value on one face

In any band face $F$ of dimension $l\ge32$ with no $g=0$
corner, some error set has frequency at least $2^{-9/4}$.
To see this, count marked incidences within the face. The
proportion of nonordinary offsets is at most $4/l$, since
each such vertex has every incident edge marked at an end
and there are at most two marks per corner. The average number
of marks per corner is therefore at most $1+4/l$.

For the partition by $T$, the base-two entropy of the class
frequencies is bounded by the average number of incident edges
across classes. Indeed the cube edge-isoperimetric inequality
gives at least $|A|\log_2(2^l/|A|)$ boundary edges for each
class $A$. Equivalently, tensorize entropy for its indicator
on independent fair bits and sum over classes. Every crossing
edge is marked at an end, so the entropy is at most
$2+8/l\le9/4$. This proves the frequency claim.

## The odd map

Give every possible pair $(H,T)$ a distinct real number.
For each nonempty face $F$ of dimension at most $d_0$ choose
a number $u(F)$ belonging to a corner of $F$, using a most
frequent $T$ there. Use arbitrary tie breaking. We need these
numbers and the other assignments below only on faces inside
the band and may extend arbitrarily elsewhere.

At each face center assign the following vector, extending
linearly over the barycentric subdivision of the skeleton.

1. Use the mean rank $p$ on the face.
2. Use sixteen indicators, one for the presence anywhere in the
   face of each possible $H$ with $g=0$.
3. Use 156 indicators for the ten counts, one for reaching
   each positive threshold through the truncation.
4. Use the powers $u(F)^j$ for $1\le j\le d_0-173$.

There is a point having the same vector as its antipode.
Indeed an odd map from $S^{d_0}$ into the skeleton is obtained
by evaluating a polynomial of degree at most $d_0$, with unit
coefficient vector, at $q$ distinct real arguments. Divide by
the $(d_0+1)$-st smallest absolute evaluation, which is positive,
and clip to $[-1,1]$. At most $d_0$ coordinates are interior.
Apply Borsuk–Ulam to the composite.

The point gives a nested chain of faces with positive barycentric
weights, and the antipodal point uses the opposite faces with
the same weights. Their common mean rank is $q/2$. Every corner
of the largest face thus has rank within $d_0$ of $q/2$,
which is in the band since $q/2\ge r-1/2$ and $h>d_0$.
This also holds if $m=1$, using $q\ge 2r-1$ and $r\ge d_0+2$:
in that case the integer rank is at least two and at most $q-2$.

Each indicator in steps 2 and 3 is nondecreasing on each chain.
Equality of its weighted means forces equality at each chain
position, since the weights are positive. Thus no face of
either chain contains a corner without errors, by the test
excluding equal $(H,T)$ on opposite faces. Also the two count
vectors agree position by position.

## Bounding the number of distinct representatives

Split one chain into at most 157 consecutive pieces on which
the ten counts do not change. For any piece with largest face
$G$, take any face $F$ of dimension at least 32 at least three
dimensions below $G$. We have (3). The chosen error set of
$F$ has frequency at least $2^{-9/4}-0.01>1/5$ in $G$. Thus
at most five different such error sets can occur in this piece.
For each set of names its size is fixed, so (2) allows at most
six readings $H$. There are at most three remaining faces in
the top three dimensions of the piece. The entire chain has
at most 32 faces of dimension below 32. Hence at most
$$
                         32+157(5\cdot6+3)=5213
$$
distinct numbers occur in either chain separately.

The two distributions of chosen numbers thus have combined
support size at most $10426$. Their moments through degree
$d_0-173$ agree by step 4, and the zeroth moments also agree.
Vandermonde inversion shows that the distributions are identical.
This forces a common pair $(H,T)$ at two corners in the largest
face and its opposite, which was impossible. This proves (1).

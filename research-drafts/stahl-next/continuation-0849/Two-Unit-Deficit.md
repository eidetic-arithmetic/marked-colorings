# Every marked saving loses two units within two exchanges

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Half a column](Half-Column.md#result) ·
[Complementary extension](Cut-Paths.md#an-integer-inequality-on-every-path) ·
[Four-face check](split_faces.py)

## The theorem

Suppose a coloring of $KG(2n,n-1)$ with $W+3$ names meets
demands $1+e(C)$, where the nonnegative integral point weights
sum to $W$. Take any monotone complementary extension $P$ to
the middle layer. There are two $n$-sets $X,Y$ differing
by one or two exchanges with
$$
       |P(X)\triangle P(Y)|\ \le\ e(X\triangle Y)-2.
$$
In terms of [the two distances](Opposite-Slices.md#two-distances),
some pair at distance at least $n-2$ therefore has excess
at least five. There is no minimization hypothesis.

Add stars to equalize all weights to $s$. They contribute
exactly the corresponding increase in the baseline on each
pair. Write $D$ for palette distance, $d$ for Johnson distance.
Assume towards a contradiction that
$$
                D(X,Y)\ge 2s d(X,Y)-1\quad(d(X,Y)\le2).      \tag{1}
$$
We use $n\ge7$ by [strict localization](Strict-Half.md#strict-localization).
Use the [offset calculation](Defect-Fans.md#the-offsets).
High vertices have $sn+2$ names, low vertices $sn+1$, out of
$2sn+3$. Same-type neighbors have distance $2s$. Across types
the distance is $2s+1$ on a full edge or $2s-1$ on a defect.
At a high vertex, a step loses and gains respectively

* $s,s$ towards another high,
* $s+1,s$ on a full edge,
* $s,s-1$ on a defect.

At any vertex a defect and an exchange disjoint from it
have disjoint changes, and the latter is never a defect,
by (1).

We will assign each high vertex the first name outside
a set containing all names on its closed neighborhood.
Order the names just once. There is a correction to the set
at certain vertices with a whole column of defects. It is
essential to handle exactly these vertices since the
[half-column argument](Half-Column.md#result) already
forces many defects in one column. The dual rule at low
vertices gives negative labels. The contradiction will
come from an antipodal four-sphere.

## Local lists and private defects

Write $X_a^j=X-a+j$ for the entry at high $X$ with departure
(row) $a$ and arrival (column) $j$. A regular row has no
defect. Let
$$
    G_j(X)=\bigcup_{a\in X}\big(P(X_a^j)\setminus P(X)\big).
$$
This list has at most $s$ names by the
[gain capacity](Local-Deficit.md#the-local-obstruction).
Each nondefect in the column uses all $s$.
All losses within a row lie in one list of at most $s+1$.
Indeed for any $B$ of size $n+1$, the palette at its
complement has size at least $s(n-1)+1$. Thus
$|P(B)|\le sn+s+2$. Take $B=X+j$ for the gain bound,
and use $|P(X-a)|\ge s(n-1)+1$ for losses.
Dualize at low vertices by complementing the points and the
names. We abbreviate vertices by their palettes in set
operations on names.

If at least two defects at high $X$ add $k$, all its
defects add $k$. They have identical gains $F$ and disjoint
losses $E_a$. Every other entry in that column is high.
Here and below this includes the possibility of **no**
other entry. We give the details to avoid any assumption
on the number of regular rows.

For defective entries $Y_a=X_a^k,Y_b=X_b^k$, at low $Y_a$
the flat step to $Y_b$ removes $b$. It uses all $s$ available
losses. An exchange removing $b$ disjoint from $Y_a\to X$
exists and uses the same losses, so these avoid $Y_a\setminus X$.
Thus the two defect gains agree by size. Distance $2s$ gives
disjoint losses. A full step in the column would lose $s+1$
names meeting each $E_a,E_b$ in one name, by distance to
the two lows and nesting of the gains.
But another arrival in that row avoids both sets and loses
at least $s$ names from those $s+1$ places.

Fix an $(n-1)$-set $A$. In the lower clique of its extensions,
a low $Y=A+k$ is **shared** if it has defects to at least
two high extensions. Then it has defects to every high
extension by the dual calculation. For any two of these
$X=A+i,T=A+j$,
$$
   Y\setminus X=Y\setminus T=F,\qquad
   (X\setminus Y)\cap(T\setminus Y)=\varnothing .
$$
Thus $Y$ contains $X\cap T$ of size $sn-s+2$. Two low
extensions intersect in just $sn-s+1$ names, so there
is at most one shared low. Call a defect **private** in
the clique if its low end has just one defect there.

If the row removing $i$ at $X$ and that removing $j$ at
$T$ have a shared low $A+k$, and some $a\in A$ is regular
at both vertices, then
$$
                     G_k(X)=G_k(T)=F+c                        \tag{2}
$$
for a single extra name $c$. Here is the local
[capacity argument](Half-Column.md#what-two-defects-force).
Write $R=A-a+i+j$, $U=A-a+i+k$, $V=A-a+j+k$.
$R$ contains both $X\setminus Y$ and $T\setminus Y$ by
disjointness at $X,T$. At $Y$ the steps to $U,V$ each
avoid one of the defects as exchanges, so use the same
$s$ losses $L$. The extra at $X$ occurs in $U$, outside
$X,Y,T$ since $Y\to U$ cannot gain any of $T\setminus Y$.
Similarly at $T$. The upper palette over $R,U,V$ has size
at most $sn+s+2$. It contains $(Y\setminus L)$ and both
disjoint differences, already $sn+s+1$ names. This proves (2).

## The direction supplied by a private defect

Suppose $T=A+j$ has a private defect to $A+k$ and
$X=A+i$ is another high extension. At $X$, step $i,j$
is flat and $i,k$ full. Their losses are nested with
sizes $s,s+1$. By the defect between the ends, $G_j(X)$
and $G_k(X)$ meet in exactly one name. Say $j$ is a
source towards $k$ at $X$. We use only sources witnessed
this way.

* Every entry in column $k$ is low. An entry in any other
  row that was high would contradict (1) against $T$,
  by the common gain.
* Every low entry in column $j$ is defective. Indeed if
  such an entry in row $b$ were full, the low entry at
  $b,k$ would have to be defective since two full steps
  in a row with overlapping gains are impossible. The
  two full steps $b,j$ and $i,k$ have disjoint losses
  by (1) since they share a gain. The defective losses
  at $b,k$ lie in the full losses at $b,j$. Thus the
  low entries $b,k$ and $i,k$ differ on $2s+1$ losses
  and one gain, impossible.
* Wherever the two steps are nondefective, their ends
  are joined by a private defect, by the same calculation
  with nested losses. The step to the low entry from $X$
  is full, ruling out sharing.

At most one high extension has private defects in this
clique. Otherwise let $X,T$ have private defects to
$A+k,A+l$ respectively. At $X$ we have the source
$j$ towards $l$, and at $T$ the source $i$ towards $k$.
For any $a\in A$, steps removing $a$ into these two columns
at either vertex are nondefective because they are disjoint
from that vertex's private defect. Thus at $A-a+i+j$ we
get defects exchanging $j,l$ and $i,k$, contradicting (1).

## Completing a column with no regular row

At high $X$ take the closed-neighborhood union
$$
                   U_0(X)=P(X)\cup\bigcup_{j\notin X}G_j(X).
$$
It has size at most $2sn+2$. We define $U(X)$ equal to
$U_0(X)$ with one possible addition.

Suppose every row at $X$ is irregular. Then all defects
add the same point $k$ and the entries $Y_a=X_a^k$
all have the same gains $F$ of size $s-1$. Suppose further
that **in some row** $a$ the low $Y_a$ is shared and a high
$T_a=X_a^j$ has a private defect to $X_a^l$. Thus $j$
is a source towards $l$ at $X$. Both columns are everywhere
nondefective, so for every $b$ we have a high $T_b=X_b^j$
with a private defect to $X_b^l$.

**In every row $b$, the low $Y_b$ is shared, and the
gain lists $G_k(T_b)$ are all the same $F+c$.**
Indeed $T_a$ has two defects removing $j$ with different
arrivals, so all other rows there are regular. Its gain
list on $k$ has the form $F+c$. For $b\ne a$ the vertex
$$
                       R=X-a-b+j+k
$$
contains $c$. The name $c$ is outside $X$. It is absent
from $T_a,Y_a$ and the step $Y_a\to R$ avoids the changes
of $Y_a\to X$. Thus $c$ is absent also from $T_b$ and
$Y_b$, since their gains from $X$ are $G_j(X)$ and $F$.
Now $R$ is reached from $T_b$ on adding $k$, so its
gain list contains $c$. The step $T_b\to Y_b$ misses
$c$ and is defective. Its gains are $F$ by sharing.
This proves the assertion.

In exactly this situation adjoin $c$ to $U_0(X)$.
It is unambiguous by uniqueness of the high extension with
a private defect in each row. It is affordable since
$|G_k(X)|=s-1$. In all cases $|U(X)|\le2sn+2$.

## Labels in a clique

Fix a total order on names. Label a high $X$ by the first
name outside $U(X)$. Label a low by the negative of the label
of its complement. A positive name is absent throughout the
closed neighborhood of the vertex, a negative name present
throughout that neighborhood. Thus **no opposite labels occur
at distance at most two**. Say that neighbors of one type
split when their labels differ.

Consider a lower clique on $A$ with at least two highs.
Put $Q=\bigcup_{i\notin A}P(A+i)$. At any high $X=A+i$,
the only names $U_0(X)$ can add to $Q$ are at most one
per defective entry in row $i$. Indeed every nondefective
entry in this row realizes its whole gain list.

* Suppose some $T=A+j$ has a private defect. All other
  highs have identical $U$, contained in $U(T)$. If there
  is no shared low, these other sets are $Q$, since the
  correction requires sharing in every row. If there is
  a shared $A+k$, the high $T$ has all rows other than
  $j$ regular. The others have $U=Q\cup G_k(T)$, by (2)
  when there is any regular row and by the correction
  otherwise. Thus any split involves $T$, and at the
  other vertex $j$ is a source.
* Otherwise no correction occurs here. A split requires
  a shared $A+k$, and all high extensions have $U$ equal
  to $Q$ with at most one extra name, from column $k$.
  There is no common regular $a\in A$ at the two ends of
  a split by (2).

In particular at most two positive labels occur in the
clique. In the second case each must be among the first
two names outside $Q$.

**If highs $X=A+i,T=A+j$ split, all the lows in the
clique have the same label.** Choose $Y=A+k$ private at
one of them in the first case, shared in the second. Then
for every $b\in A$,
$$
            X_b^k,\ T_b^k\quad\text{are not both high}.       \tag{3}
$$
For a private defect this is the target-column rule at the
other end. For a shared one in the second case, some end
has row $b$ irregular, and its defect there must add $k$.

Take any other low $A+t$. At $Y$ no defect adds $t$, since
it would have to remove $k$ by comparison with the defect
to a high, and $A+t$ is low. Apply the preceding classification
dually to the upper clique on $A+k+t$. If $Y$ splits from
$A+t$, the latter has a private defect there and $Y$ has
a source removing $k$ towards some $b\in A$. All steps at
$Y$ removing $b$ must lead to highs. The two adding $i,j$
contradict (3).

## A three-label path must use a source

Suppose high $X$ has high neighbors $H,T$ with all three
labels different. In at least one of the two lower cliques
of these edges, **the other end has a private defect**.
Thus at $X$ at least one of the two arrivals is a source.

Indeed assume neither has such a defect. The two rows
at $X$ are different by the lower clique bound. In each
of them $X$ has a defect by the split classification.
Thus all defects at $X$ add the same $k$, with common
gains $F$. In both rows the union of the extension palettes
is the very same set
$$
              P(X)\cup F\cup\bigcup_{l\notin X,\ l\ne k}G_l(X).
$$
At $X$ the correction cannot apply, since it requires
another high with a private defect in **every** row.
At $H,T$ the only possible defect in the respective
common row is a shared one. In that case it accounts for
the unique defect at $X$ there. No third high can have a
private defect since then the split would involve that
third high. Thus there is again no correction. A row
without a defect already excludes correction. Hence
each of the three $U$ sets extends the displayed union
by at most one name. The three labels would be among
the first two available, impossible.

In any upper clique there are at most two positive labels.
Otherwise take three highs with different labels, starting
with the one whose label is last in the name order. By the
path rule one of its two neighbors has a private defect
in their lower clique. That neighbor's $U$ contains the
starting $U$, so its label cannot be earlier.

Dualizing gives the following bounds on **every clique**.
There are at most two labels of either sign and at most
three labels in total. Indeed every clique is contained
in a lower or an upper clique, as is seen by fixing one
edge and considering which departure or arrival a third
vertex can share with it.

## The four-dimensional obstruction

Use cellular chains over $\mathbb F_2$. Take the four-skeleton
of the hypersimplex of $n$-subsets of $2n$ points, acted on
by complementation. Every face of positive dimension $h$
here varies on $h+1$ points and has diameter at most two.
There is an equivariant map to this skeleton from the
antipodal $S^4$. Indeed use the
[polynomial scores](Four-Step-Faces.md#central-faces-from-scores)
of degrees one through five with coefficient vector on $S^4$.
The maximizing face of the score varies on at most five
tied arguments. Subtracting a sufficiently small fixed
positive multiple of squared distance to the center gives
a continuous unique maximizer in the skeleton, by the
compactness argument there. Negating the score complements
the maximizer.

Take as target the simplicial complex of signed names,
allowing at most two of each sign in a simplex and no
opposite pair. Sign reversal acts freely on its nonempty
simplices. We construct an equivariant augmentation-preserving
chain map from the four-skeleton to this three-dimensional
complex.

On vertices use the labels. On edges and triangles use
the simplicial image, zero if degenerate. The same works
on tetrahedra. For a three-face of type $J(4,2)$, an
octahedron, proceed as follows.

* If monochromatic in sign use the zero three-chain.
  Each triangle already maps to zero.
* If a diagonal has opposite signs, subdivide along any
  such diagonal. Otherwise use the diagonal of the minority
  sign. Take the sum of the four simplicial tetrahedron
  images. In the mixed-diagonal case same-sign vertices of
  each tetrahedron form a clique. In the minority case
  there are two of each sign. Thus all images are allowed,
  and the boundary has the prescribed value.

This three-chain is independent of the choice. Indeed a
three-cycle in the target using at most two positive labels
or at most two negative labels is zero. Each tetrahedron
has two vertices of each sign, and deleting a vertex
of the restricted sign would expose a face with just
one possible completion among the labels used. A choice
between mixed diagonals gives a three-cycle by subtraction.
With three mixed diagonals the three positives form a
clique, and with exactly two, one sign has only two
vertices. Thus the difference vanishes. The construction
respects both sign reversal and relabeling within each
sign on any face.

On a four-face use the zero four-chain. We need its
boundary to map to zero. This is immediate for a simplex
by the clique bound. Up to complementation the remaining
type is $J(5,2)$. The check below proves exactly this
vanishing.

Such a chain map is impossible. Apply cellular approximation
to the sphere map equivariantly, using the hemispheres of
nested equators as cells. This works by ordinary relative
cellular approximation on one disk from each free pair
and reflection on its mate, extending the homotopy to the
remaining cells at each stage. Composing on chains gives
chains $c_i$ in the target, one for the positive hemisphere
in each dimension $0$ through $4$, with
$$
    \epsilon c_0=1,\qquad \partial c_i=(1+\tau)c_{i-1},
          \qquad c_4=0,
$$
where $\tau$ is sign reversal and $\epsilon$ augmentation.
Since the basis is free in pairs, $\ker(1+\tau)=
\operatorname{im}(1+\tau)$. Thus $c_3=(1+\tau)b_3$,
then $c_2+\partial b_3=(1+\tau)b_2$, and so on down to
$c_0+\partial b_1=(1+\tau)b_0$, contradicting augmentation.

## What the ten-vertex check uses

Run [split_faces.py](split_faces.py) with

~~~sh
leancap-run python3 -B split_faces.py
~~~

The ten vertices are the edges of a five-point set. The
cliques to check are stars and triangles. Enumerate sign
patterns up to point permutations, keeping at least three
of each sign by the three-cycle observation. Partition the
vertices of each sign into at least three classes, naming
the classes in order of first occurrence. Enforce the
clique bounds. The tetrahedral facets are the five stars,
the octahedral ones their five complements within the
ten vertices. Count mod two each distinct four-label image
of a tetrahedron after the indicated subdivisions.

On each pattern with nonzero count vector enumerate
subsets of the opposite-sign edges as defects, requiring
that the defective neighbors of any vertex form a clique.
This last condition is exactly the prohibition on two
disjoint defective exchanges. For each test at a low
vertex complement the sets locally, so we can describe
the tests at a high $X$. A column is **possible** if
every visible low entry in it is defective. Every source
column is possible. Here visible means inside the ten
vertices.

1. On a three-label path of highs at least one arrival
   at the center must be possible by the path rule.
2. For high neighbors $X=A+i,H=A+j$, if a visible
   $A+k$ has a defect to $X$ but none to $H$, then
   it is private at $X$ even in the full clique. Thus
   column $i$ at $H$ is possible, and all entries in
   column $k$ there are low.
3. Suppose $X,H$ split and $j$ is impossible at $X$.
   There is no private defect at $H$ in this row.
   Thus $X$ has a defect in row $i$. If $X$ has a
   visible defect in a different row adding $k$, then
   the row-$i$ defect must add this same $k$. In
   particular $k\notin H$ and $A+k$ is visible. Test
   (3) on visible departures. If $H$ also has a defect
   to $A+k$, the row has no private defects at all.
   Then all defects at $H$ add $k$, since no other
   defect occurs in its row $j$ and every other row
   must use $k$ if defective.
4. If neither direction of a split is possible and
   a visible $A+k$ has defects to both ends, we can
   enforce the same shared-case rules at once. No
   private defect can occur in this row.

These are necessary conditions whatever happens outside
the face. The totals are 26 sign patterns, 53 partitions
passing the clique bounds, 12 nonzero vectors and 40,300
defect sets to test across them. None passes. This gives
the required boundary vanishing and completes the proof.

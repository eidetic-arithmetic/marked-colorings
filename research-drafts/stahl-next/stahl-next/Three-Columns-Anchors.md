# Anchoring signed chains at three weighted points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge4$, $n\ge2k$ and give three designated points nonnegative
integer weights of total $W\le6$, with zero weight elsewhere.
For demand $1+e(S)$ on each $k$-set and disjoint palettes on
disjoint sets the exact price is
$$
                         n-2k+2+W.
$$

More generally let $k\ge5$, $n\ge2k+2$, with **arbitrary** $W$
on these points. Suppose $n-2k+1+W$ names suffice. Choose one name
at each ordinary site, a $k$-set avoiding the marks. Then in
every ordering of the ordinary points there are disjoint
interlacing $(k-5)$-sets $A,B$ such that at least $n-2k+8$
different chosen names occur on sites avoiding $A$ or avoiding
$B$. At $k=5$ use the empty pair.

We give a criterion for going further. It uses only lists on sets
of **free points** and works with any number of successive local
changes of the chains.

## A criterion with varying ranks

Write $m=n-3$, $p=m-2k+2\ge1$. On the signed ordinary ground
a face $\sigma=(A,B)$ has
$$
 a=k-1-|A|,\qquad b=k-1-|B|,\qquad d=m-|A|-|B|=p+a+b.
$$
Call the face small if $a,b\ge0$, and deep if $a,b\ge3$.
Consider two lists on a deep face. The first lists the names on
sites $A+R$ with $R$ an $(a+1)$-set of the $d$ free points.
The second uses $B+S$ for $(b+1)$-sets $S$ of those points.
These are the **anchored lists** at $\sigma$.

Fix $3\le h\le k-1$. Assume that every deep face with
$a,b\le h$ and $\min(a,b)<h$ satisfies
$$
 \text{the two anchored lists are not equal sets of size }d+1.
                                                               \tag{1}
$$
Write $P(E)$ for all ordinary names visible off $E$. We claim
that in every ordering there is an interlacing pair with $a=b=h$
and
$$
                    |P(A)\cup P(B)|\ge p+2h+1.                 \tag{2}
$$

For $h=4$ the hypothesis is automatic. Indeed if $b=3$, deleting
any free point leaves at most $p+1$ names on the first side,
by the demand on $B$ with this point and the three marks.
Each name has a witness surviving $d-a-1=p+2$ such deletions.
Thus the first list has size at most $d(p+1)/(p+2)<d$.
Exchange the sides for $a=3$. This proves the second assertion of
the theorem from the criterion. At a saving, $W\le6$ leaves
at most $p+8$ names in total, contradicting (2). The upper
bound and the two smallest orders follow as in the
[three-unit proof](Three-Units-All-Ranks.md#theorem).
At $k=4$ the entire ordinary palette has size at most $p+6$
since deleting any point leaves at most $p+1$ names and each
site misses $p+2$ points. Apply the
[previous local bound](Three-Columns-Local.md#theorem).

## Comparing any chain of anchors

Use the [signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
over $\mathbb F_2$. Keep all faces with $a,b\le h$. We first
work away from the last faces $a=b=h$. An anchor is a deep face
$\theta=(L,M)$ contained in the face under consideration.
Always allow the empty anchor $0=(\varnothing,\varnothing)$
as well. For $\theta\le\sigma$ permit positive names on
ordinary sites containing $L$ and avoiding $B$, and negative
names from sites containing $M$ and avoiding $A$. Thus for
$\theta=0$ the lists are $P(B),P(A)$, while for
$\theta=\sigma$ these are precisely the anchored lists in (1).
These permissions shrink both on enlarging $\sigma$ and on
enlarging $\theta$.

For **every** nonempty chain of anchors
$T=(\theta_0<\cdots<\theta_j)\le\sigma$ use the ordinary
permissions of $\theta_0$. Include also the comparison symbol
described below, and always forbid opposite signs of one
symbol in a simplex. We construct chains $F_T(\sigma)$ of
dimension $d+j$ satisfying
$$
 \partial F_T(\sigma)=
    \sum_{\rho\gtrdot\sigma} F_T(\rho)
      +\sum_{i=0}^{j} F_{T-\theta_i}(\sigma),                  \tag{3}
$$
where empty subscripts contribute zero. Use ordinary boundary
at dimension zero and require a vertex there. Work in increasing
$d$, then increasing $j$ except for an explicit simultaneous
choice on deep faces. Every prescribed boundary is a cycle,
by two-step cancellation and the same vertex augmentation
on both ends of a one-dimensional cell. Make choices compatibly
with reversal. All faces before the last step are nonempty.

On nonsmall faces use the simplicial image of the subdivided
dual cell times the ordered $j$-simplex. In detail, vertices
are pairs of an enlargement and an anchor index. Use the
triangulation by chains in the product order. At a vertex
choose a side of the enlargement containing a site, taking
the side with the least point among eligible sides. This rule
commutes with reversal and is independent of the subscript.
Give the vertex the signed name of a site containing that
side's anchor at the given index. Choose the site as a function only
of the side and its anchor. Opposite names on a flag come from
disjoint sites. Taking the simplicial image, with degeneracies
zero, gives (3) by the product boundary rule.

## Small faces with at least one bounded list

For a single anchor, use the
[three-mark comparison](Three-Units-All-Ranks.md#comparing-columns)
with its restricted ordinary lists. Thus a tight pair of
$(k-1)$-sets has the same $p$ names in both restricted lists.
Compare the vectors of actual one-mark palettes as before.
For a subscript $T$ allow every sign of the comparison symbol
$*$ obtained on tight extensions for **any anchor in $T$**.
This respects both types of boundary in (3).

Here are details justifying the comparison under restriction.
For a fixed anchor each side's list depends only on the
opposite set. In comparing one full side $X$ to a disjoint
$(k-2)$-set $Y$ on the opposite side, the ordinary list off
$Y$ still lies in every $K_i(Y)$, the complement of the
palette on $Y$ with the two marks other than $i$. The list
off $X$ still avoids $V_i(X)$, the palette at $X+i$.
Thus the common names number at most $p$ and any $p$ of them
determine $V_i(X)=K_i(Y)$ minus those names. Shrinking a
full side by one point here can always retain its anchor.
Consequently the two vectors at a tight pair differ by the
same disjointness count as before. Fixing one full side fixes
the comparison. Two $(k-2)$-sets with the same $p+1$ names
cannot have a tight extension since the extra name would
lie in every column on both sides.

At a small face with $\min(a,b)\le2$, cone to an ordinary
name having just one sign whenever the two ordinary lists
differ. For $j=0$ the
[original equal-list checks](Three-Units-All-Ranks.md#relevant-faces)
now apply. For $j\ge1$ in the equal case the common size is
at most $p+1$, and at most $p$ when $a+b\le1$. Thus even
with the symbol the number of available names is less
than $d+j$ except possibly for $a=b=0,j=1$ with $p$ common
names. There the pair itself is tight for the first anchor.
Every tight comparison is at this very pair, with its same
actual vectors, so gives just one sign. Cone to that sign.
All other equal cases for $j\ge1$ have zero right side by
dimension. This proves (3) up to the deep faces.

## Two omissions

On small faces constructed so far we have the following.

* When $a+b\ge3$ no term uses $*$.
* When $b\ge2$ no term consists entirely of positive ordinary
  names. Similarly $a\ge2$ excludes entirely negative ordinary
  terms.

Indeed the only possible nonzero cone introducing $*$ is at
$a=b=j=0$ with $p$ ordinary names. For $j=1$ at that same
pair and equal lists of size $p$, a chain of dimension $p+1$
cannot itself use just $p+1$ symbols. Follow any occurrence
through (3) to its introduction. The $p$ initial ordinary
names persist in both lists and each subsequent cone adds
a distinct ordinary name. At $a+b=3$ with $a,b\le2$ at most
two extra names exist in the union of the lists. At $a=0,b=3$
consider the step from $b=2$ to $b=3$ on this path. At $b=2$
the two lists again give at most two extra names, so the
subscript there must be a single anchor. The fixed full side
then has the original list of size $p$ off it, leaving at most
one extra name for two cones. The same holds on reversing
sides. No further introductions are possible, proving the
first omission.

For the second, $b=2$ gives at most $p+1$ positive names,
too few. At $b\ge3$ any entirely positive ordinary term
would come from such a term on the right of (3).
Induction leaves only the case of a positive enlargement
first reaching a $k$-set. Its product chain needs $p+b+j$
distinct positive names. Each maximal flag has $p+b-1$
horizontal steps, adding points, and $j$ vertical steps,
changing the anchor. A negative horizontal step would repeat
a name by the choice of the sites. Hence all horizontal
steps are positive. Before the last $b-2$ horizontal steps,
at least the first $p+2$ vertices up to and including the
$(p+1)$-st horizontal step avoid $B$ and the $b-2$ points
still to be added. Those $k-3$ deletions leave at most
$p+1$ names. This contradiction proves the second omission.

## Inserting the current face

Now let $\sigma$ be deep with $\min(a,b)<h$. Assume every
proper enlargement has been treated. We preserve both
omissions at $\sigma$, using only ordinary names.
Start with the single anchor $[\sigma]$. Its prescribed
boundary has neither entirely positive nor entirely negative
terms by the omissions at the immediate enlargements.
If its two anchored lists differ, cone to a one-sign name.
This preserves the omissions.

If they agree in a set of size $N$, the target is a signed
sphere on $N$ names. For $N<d$ the prescribed boundary
vanishes by dimension, and for $N=d$ it vanishes since it
omits the all-positive facet of the sphere. By (1) the
remaining case is $N\ge d+2$. Fill the $(d-1)$-cycle by a
$d$-chain using the homology of the sphere. Remove any
all-positive $d$-simplex by adding the boundary of its cone
to an unused name with negative sign. This creates only
mixed terms. Likewise remove any all-negative simplex.
This gives $F_{[\sigma]}(\sigma)$ as required.

Take all longer subscripts ending in $\sigma$ to have value
zero at $\sigma$. For a subscript $T$ not ending there put
$$
 F_T(\sigma)=
    \sum_{\rho\gtrdot\sigma} F_{T,\sigma}(\rho)
       +[|T|=1]F_{[\sigma]}(\sigma).                            \tag{4}
$$
Here $T,\sigma$ means append this last anchor. These terms
have precisely the required dimension and permissions.
They retain both omissions. Formula (4) makes (3) true at
every longer subscript ending in $\sigma$. Taking its
boundary gives (3) at $T$ itself. Indeed the two successive
enlargements cancel, deleting the appended anchor gives
the first sum in (3), and deleting any earlier one gives
the corresponding term of the second sum by (4). For $|T|=2$
each of these two earlier deletions gives one additional
$F_{[\sigma]}(\sigma)$, which cancel in the sum. At a
singleton $T$ the extra sum for $[\sigma]$ cancels with
$\partial F_{[\sigma]}(\sigma)$. Thus no compatibility
between independent choices of the single-anchor fillings
is required.

## Alternating parity

Suppose (2) fails in some ordering. On each alternating pair
with $a=b=h$ the immediate chains for the empty anchor
$[0]$ sum to a $(p+2h-1)$-cycle. There is no comparison
symbol and neither entirely positive nor entirely negative
terms occur. It is zero since at most $p+2h$ different names
are available, and even at equality the whole signed sphere
cannot occur. Assign zero to these pairs.

Now sum $F_{[0]}$ over alternating faces starting positive,
in each dual dimension, up to $p+2h$. Equation (3) gives
$\partial x_i=(1+\tau)x_{i-1}$ by the
[alternating word identity](rainbow-pairs.md#counting-interlacing-pairs).
All immediate enlargements here have $a,b\le h$. If the last
pair is empty, its vanishing says directly that the sum over
singletons of both signs is zero, so put $x_m=0$. In all
cases the alternating count starts odd at the single vertex
$x_0$ and must remain odd, whereas $x_{p+2h}=0$. This proves
the criterion.

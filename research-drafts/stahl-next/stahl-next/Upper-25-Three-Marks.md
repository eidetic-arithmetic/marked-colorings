# Three marks and four prescribed four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $l=m+3\ge14$ points designate three marks of nonnegative
integral weights $w_i$ of sum $W$. The other $m$ points are
ordinary. Let $R_1,\ldots,R_4$ be four four-sets, called rows.
Give each five-set $S$ demand
$$
                  1+e(S)-\#\{j:R_j\subseteq S\},
              \qquad e(S)=\sum_{i\in S}w_i .
$$
Give disjoint sites disjoint palettes. Write $p=m-8$. The
following conditions suffice to force **at least $l-8+W$ names**.

1. The ordinary parts of $R_1,R_2$ are disjoint, as are those
   of $R_3,R_4$. Every ordinary six-set has an allowed five-set,
   meaning one containing no row.
2. Every ordinary triple contains a pair which together with
   the three marks contains no row.
3. For two of the three choices of mark $i$, every ordinary
   four-set $X$ admitting all three $X+j$ free of rows has a
   triple $T\subset X$ such that $T$ with the two marks other
   than $i$ contains no row.
4. Choose one name on each allowed ordinary site. Write $O$ for
   all chosen names and $P(A)$ for those chosen at sites disjoint
   from the ordinary set $A$. The choice can be made with
   $|O|\le p+3$. Require $|P(\{x\})|\le p+2$ at each point
   outside all four rows. For distinct ordinary points $x,y$
   belonging to exactly the same **nonempty** list of rows,
   require $\min(|P(\{x\})|,|P(\{y\})|)\le p+2$.

The upper bound uses the ordinary Kneser coloring and stars.
The main issue in the lower bound is that four row symbols and
one comparison symbol can bring the number of symbols **up to**
$m$. At the last two sizes we will use two different omissions
of signs in the same construction.

## The signed chains

Suppose $b=p+2+W$ names suffice. Use [dual cells over the field
of two elements](rainbow-pairs.md#signed-faces-and-alternating-words)
on the ordinary points. At a nonempty signed face $(A,B)$ of
size $s=|A|+|B|$ we construct a chain $F(A,B)$ of dimension
$d=m-s$ on signed symbols. We require
$$
               \partial F(A,B)=\sum_{\rho\gtrdot(A,B)}F(\rho)
                  \qquad(d>0).
$$
Use vertices for $d=0$ and make choices in opposite pairs
under reversal. At every step the incoming chain on the right
is a cycle, by cancellation of two-step enlargements or even
augmentation when $d=1$.

The symbols are $O$, the four rows and a comparison symbol $*$.
No simplex uses both signs of any symbol. Permit the positive
names in $P(B)$ and the negative names in $P(A)$. Use the
[row rule](Upper-25-Two-Marks.md#the-permitted-signs), permitting
$+R_j$ when
$$
                 B\cap R_j=\varnothing,\qquad |A\setminus R_j|\le1
$$
and likewise in reverse. Call a face clear if it permits no row.
At a clear face every five-set through one side avoiding the
other side is free of rows, even with marks. All permissions
decrease on enlargement.

Whenever a row has just one sign, **cone to it first**, even
at large faces. At a vertex just use that sign. A row with both
signs requires disjointness from $A\cup B$ and $|A|,|B|\le1$.
Thus for $s\ge3$ we have only row cones and clear faces.

At clear faces with a side of size at least five use the
ordinary simplicial construction. There is an allowed site on
such a side by clearness at size five and condition 1 beyond
five. Label by its chosen name with the sign of that side,
choosing equivariantly. Use a fixed choice of the allowed
site depending just on the side. Map the flags in the subdivided
dual cell by these labels, dropping degenerate simplices.
In a nondegenerate flag with all labels positive, every step
adds a positive point, since otherwise a label repeats.

## Comparisons at clear faces

Use the [three-mark comparison](three-marks.md#what-is-needed-from-the-marked-sites).
A tight pair is a clear pair of disjoint four-sets $X,Y$ with
$P(X)=P(Y)=C$ of size $p$. Write $V_i(X)$ for the palette on
$X+i$, trimmed to $1+w_i$, and $K_i(T)$ for the complement
in the $b$ names of the palette on a triple $T$ with the other
two marks. Only use this notation at sites free of rows.

For disjoint $X,T$ we have $V_i(X)\subseteq K_i(T)$ and
$P(T)\subseteq K_i(T)$. Also $V_i(X)$ avoids $P(X)$ and
$|K_i(T)|\le p+1+w_i$. Thus
$$
                 |P(X)\cap P(T)|\le p .
$$
If this intersection contains a $p$-set $C$, we have
$V_i(X)=K_i(T)\setminus C$.

At a tight pair compare the two vectors of columns $V_i$
for the two indices from condition 3, by a fixed total order.
The vectors differ. Otherwise their two entries agree across
sides, hence are disjoint from each other and from the third
entry on one side. These three entries need $W+3$ names outside
$C$, with only $W+2$ available. Give the tight pair its
comparison sign. **Keeping one side fixed fixes the sign.**
For either compared index choose $T$ in that side by condition 3.
The opposite column is $K_i(T)\setminus C$.

Permit a sign of $*$ if a tight pair with that sign extends
the face. At clear faces with sides of size at most four and
$s\ge3$ this gives fillings as follows. A symbol with just
one sign gives a cone. Otherwise the carrier is a sphere on
the common symbols. We show their number is less than $d$,
so the incoming chain is zero. Use the zero filling in this
case.

* For two four-sets, condition 3 gives the intersection bound
  $p$ using a triple in one side. At equality a single sign
  of $*$ is present.
* For four and three the intersection bound again applies,
  since both marked sites used are free of rows by clearness.
  There is at most one sign of $*$ since the full side stays
  fixed.
* A whole side of size two has palette of size at most $p+1$
  by adjoining all three marks. Every side of size three or
  four has this bound by condition 2. At size six we have
  $d=p+2$. For four and two at most one sign of $*$ can occur.
  For two triples $A,B$ with $P(A)=P(B)=D$ of size $p+1$,
  a tight extension $X,Y$ would have $C\subset D$. Using
  $K_i(B)$ and $K_i(A)$ at the clear face forces the single
  name in $D\setminus C$ into every entry of both vectors,
  impossible across distinct marks.
* At sizes three through five one such side bound always applies
  and $d\ge p+3$.

When the two ordinary lists differ, take an ordinary cone in
preference to the comparison symbol.

## Which simplices cannot occur

Delete the row vertices from a simplex, leaving its ordinary
vertices and possibly the comparison symbol. Call this its
remainder. For $s\ge3$ **no term has remainder consisting of
$p+2$ or $p+3$ positive names and a sign of $*$**, or the
reversal of such a remainder.

Indeed a row cone leaves the remainder unchanged. Follow a
contributing term up through row cones to a clear face. Its
simplex now has only the remainder. With $p+2$ names and $*$
this forces $s=6$ by dimension. Both sides must have size at
most four for $*$ to occur. The negative side then has at
least two points and palette of size at most $p+1$. With
$p+3$ names and $*$ this forces $s=5$. Again the negative side
is nonempty, and size at least two would give the same bound.
For a negative singleton the positive side has size four and
its list has at most $p+1$ names. Thus in the case at issue
the ordinary lists differ. Our preference for an ordinary cone
would require an incoming term with $p+2$ positive names and
$*$ in the remainder, already excluded at size six.

## Two singletons outside the rows

Consider $A=\{x\},B=\{y\}$, with both points outside all four
rows. All row symbols have both signs. The incoming cycle has
no term containing the four vertices
$$
                        +R_1,+R_2,-R_3,-R_4 .
$$
Indeed if the new point is positive it must belong to both
$R_1,R_2$ for those signs to stay permitted, since $x$ is
in neither. A new negative point must belong to both $R_3,R_4$.
Both are impossible by condition 1.

We can therefore fill while preserving the remainder of every
term. On the four row symbols alone take the signed sphere
with this one facet removed, retaining its boundary. This is
a ball. Its augmented chain complex over the field of two
elements has a contraction $H$ with
$\partial H+H\partial=1$, including on the empty simplex.
For example choose bases of boundaries in each degree, lift
each basis to the next degree, and send each boundary to its
lift and each lift to zero. This uses exactness of the augmented
complex of the ball.

For each incoming term apply $H$ to its row face, keeping
its remainder. This fills the cycle. Indeed the two operations
of taking a boundary in the remainder and contracting the row
part commute, so their contributions cancel modulo two. The
new simplices are permitted since all four rows have both
signs. At the reversed pair use the reversed contraction,
which omits the opposite facet. In particular the two forbidden
types of remainder are still absent.

## Completion

At every other size-two face use a row cone when available.
For two points on the same side, each row has one sign. For
opposite singletons with no such cone the two points belong
to exactly the same rows. We have treated the case when this
list is empty. Otherwise those rows lose both signs, so at most
three row symbols remain. At least one ordinary list has size
at most $p+2$ by condition 4. Cone to an ordinary name first
if the lists differ, then to $*$ if it has just one sign.
In the equal case with no cone there are at most
$p+2+1+3=p+6=d$ symbols. At
equality the incoming cycle could only be zero or the full
sphere. The latter would contain a facet with $p+2$ positive
names and $*$ in its remainder, impossible. Thus take zero
in the equal case.

At a singleton belonging to a row, use a row cone. Otherwise
all four rows have both signs. Every immediate enlargement
of this singleton used a row cone or the contraction above, so
the forbidden remainders are absent in its incoming cycle.
Cone first to an ordinary name if the ordinary lists differ,
then to $*$ if it has a single sign. For equal lists and
no single sign there are at most $p+2+1+4=p+7=d$ symbols.
As before the remainder with $p+2$ positive names and $*$
rules out the full sphere at equality. This constructs all
required chains.

By the [alternating-word calculation](rainbow-pairs.md#counting-interlacing-pairs)
the sum $x_{m-1}$ over positive singletons has an odd number
of alternating terms counting either starting sign. There
must be at least $m$ symbols. But $|O|+5\le m$, so necessarily
$|O|=p+3$ and the target is the signed sphere on $m$ symbols.
The sum over **all** singletons $(1+\tau)x_{m-1}$ is a cycle
and must be the full sphere, since the coefficient at one
alternating facet is odd.

Read a facet with all ordinary names positive. It has to use
$*$ and all four rows. If the singleton belongs to a row,
the final row cone would need all $p+3$ positive names and
$*$ in the preceding remainder. This is impossible for a
row cone at size two by the forbidden remainders. For two
opposite points with the same nonempty row list, equal
ordinary lists have size at most $p+2$. Unequal lists would
use an ordinary cone, requiring $p+2$ positive names and $*$
in a size-three remainder, also impossible. If the singleton is outside the rows, its
two ordinary lists differ by condition 4. Its ordinary cone
would need $p+2$ positive names and $*$ in the preceding
remainder, also impossible. Thus this facet is missing at
both signs of every singleton. The contradiction proves the
theorem.

## A range with automatic palette bounds

Suppose $17\le l\le21$, the four ordinary parts are pairwise
disjoint of size at least two, and at most one pair of marks
occurs together in two or more rows. Then **the full price
holds without further assumptions**.

Indeed a six-set contains at most one ordinary row. A triple
contains at most one whole two-point projection and therefore
has a good pair. In condition 3 take an index for which the
other two marks occur together in at most one row. Rows using
at most one mark cannot obstruct any triple of $X$ there since
they would obstruct some $X+j$. For the possible row with
both marks, omit a point of its ordinary part if necessary.

Finally, for an ordinary pair $E$ the site with $E$ and all
three marks needs $1+W-h(E)$ names where $h(E)$ counts rows
lying in this site. These names avoid $P(E)$. Thus
$|P(E)|\le p+1+h(E)$, precisely the hypothesis of
[ordinary palette growth](Upper-25-Palette-Growth.md#theorem)
since $m=l-3$. This proves condition 4. At $m=11$ the same
pair bounds admit [two full singleton palettes](Upper-25-Palette-Example.md).
That example concerns only the ordinary labeling.

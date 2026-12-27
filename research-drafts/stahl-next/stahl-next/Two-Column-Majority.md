# Two marks and any number of forbidden four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $n\ge12$ points, including distinct marks $v,w$. Specify
any collection of four-sets with **pairwise disjoint ordinary
parts**, allowing arbitrary intersections at the marks. Keep
only the five-sets containing none of the specified four-sets.
Require one name plus the number of marks in the site, with
disjoint palettes on disjoint sites. The price is **$n-6$**.

This allows omitting the forbidden sites altogether. There is no
bound on the number of rows or requirement that some row meet a
mark. For a complementary result allowing more overlap and some
shorter rows, see [two units with four rows](Upper-25-Two-Marks.md#theorem).

Write $N=n-2$ and $p=N-8\ge2$. Suppose $b=p+3=n-7$ names
suffice. Choose a single name $f(S)$ at each allowed ordinary
site. Write $P(A)$ for the names chosen on ordinary sites avoiding
$A$. Order the ordinary points with the ordinary part of each row
consecutive. Call an ordinary triple good if it is allowed with
both marks. Then
$$
                  |P(T)|\le p\quad\text{for good triples }T.
                                                               \tag{1}
$$
Every nonconsecutive triple is good since every row has at
least two ordinary points.

Use the [signed count restricted to long alternating subsequences](Alternating-Window.md#keep-only-faces-containing-a-long-alternating-subsequence).
For $b$ symbols we need precisely faces containing a subsequence
of five alternating signs. For $b-1$ symbols we need only faces
containing six alternating signs. As usual the cell of $(A,B)$
has dimension $d=N-|A|-|B|$. Positive names are permitted in
$P(B)$, negative in $P(A)$. An unmatched sign gives a cone.
Equal lists give a sphere and the sole possible obstruction has
common size $d$. All choices are made compatibly with reversal,
over $\mathbb F_2$, using reduced cycles at $d=1$.

## Three names cannot be merged on ordinary sites

Suppose there are three names for which the union of their ordinary
color classes is intersecting. Empty classes are allowed, including
all three empty. Identify these names in $f$ by a map $\pi$, maintaining
**all original palettes** on the marked sites. We have $p+1$
compressed names. With one extra symbol $*$ this gives $b-1$
symbols in total.

On the faces containing six alternating signs each side contains
three points separated by the other side. If it has at least
five points, adding any two to the separated triple yields an
allowed site. Indeed a consecutive block of four wholly in this
side contains at most one of the separated points. A side of
size four is allowed with either single mark, since it likewise
cannot contain three points of a single-mark row. Indeed if it
did, two of those three would be among its separated points,
with an intervening point of the opposite side. This contradicts
containment of the entire consecutive triple on the given side.

Use the ordinary signed cell construction with the compressed
lists $\pi P(A),\pi P(B)$, each of size at most $p$ by (1).
On faces with a site use the compressed label, as in the
[flag construction](rainbow-pairs.md#images-of-the-dual-cells).
Otherwise we have sizes $44,43,33$ in either order.
Call a $44$ face tight if the compressed lists agree with size
$p$. Its two original lists then have size $p$ and are different.
Indeed equality before compression would force the two disjoint
sites $A+v,B+w$ to take four names outside a common list of size
$p$, where there are only three.

Order the original lists in any fixed total order. Give each
tight face a sign by comparing its two lists, so reversal reverses
the sign. Permit $*$ with that sign on every subface of this
tight face. This is the [extra symbol construction](three-marks.md#one-extra-symbol).
At a tight $44$ the new vertex is a cone point. At each $43$ or
$33$ face, **all tight enlargements have the same sign**. Each
original list at the smaller face contains the corresponding
$p$-element list of the enlargement and is bounded by $p$ by
(1), hence they are equal. Thus when present the extra symbol
gives a cone. Without the symbol, non-tight $44$ faces fill by
the list rule, and smaller faces have $d>p$. This gives all
required chains, contradicting the signed count on $b-1$ symbols.

## The five alternating signs

Return to the original $b$ names. In each ordinary block of four
choose a distinguished point. On each side with an allowed site
choose one avoiding the distinguished points of all ordinary
blocks wholly in that side. This is possible since any allowed
site omits at least one point of each full block. On faces with
a site take the signed image of the subdivided cell.

At a face without a site, fix five alternating positions, with
three in $A$ and two in $B$, interchanging signs if necessary.
Write $A_0,B_0$ for these sets. As above $|A|\le4$, with
$|P(A)|\le p$, and a four-set $A$ is allowed with either single
mark. Also $|B|\le5$. If six points contained an ordinary
four-block, they would contain just one, and dropping a point
of that block would leave an allowed site. Hence the only possible
obstructions have sizes $45,44,35$, for smaller sizes have $d>p$.

At $44$ the side $B$ cannot contain an ordinary four-block since
its two separated points are in different gaps. It can contain
at most one ordinary part of a single-mark row, since these
parts have size three and are disjoint. Hence it is allowed with
some mark. Extend $A$ by the other mark. As before four names
outside an equal $p$-set are impossible.

## Opposite a blocked five-set

Let $B=Q+j$, with $Q$ an ordinary block of four. For every
$x\in Q$, the four-set $B-x$ is allowed with either single mark.
Every triple inside $B$ is good, since it has at most one point
outside $Q$. In particular $|P(B-x)|\le p$.

First take $|A|=4$. An obstruction requires
$$
               P(A)=P(B)=C,\qquad |C|=d=p-1 .
$$
Write $E$ for the unused points. All immediate enlargements have
ordinary sites. Indeed $A+t$ is allowed for every $t\in E$ by
the separated triple, and $B-x+t$ is allowed for every $x\in Q$.
A nonzero boundary therefore forces distinct $c_t$ exhausting $C$
with
$$
                   f(A+t)=f(B-x+t)=c_t
                   \qquad(t\in E,\ x\in Q).
$$
This is the [degree calculation](rainbow-pairs.md#both-sides-full).
Every choice of immediate sites computes the same degree since
the site labels on a flag lie on its largest sides.

For every $x\in Q$, $A+x$ is allowed and avoids all $B-x+t$,
so its name lies in the four names outside $C$. For distinct
$x,y\in Q$ the site $(B-x-y)+v+w$ needs three names. It misses
every $A+t$, as well as $A+x,A+y$. Hence the latter two have
the same name $\alpha$, independent of $x,y$.

In fact **every triple in $B$ with both marks uses the same
three names**, namely the names outside $C$ other than $\alpha$.
Indeed such a site misses every $A+t$ and some $A+x$ for $x\in Q$.
Any ordinary site with one of those three names must meet every
triple of $B$, hence contains at least three of its five points.
These ordinary sites are intersecting, contradicting the
[nonmerging result](#three-names-cannot-be-merged-on-ordinary-sites).
Thus this boundary vanishes. Fill all $45$ cells before continuing.

## The triple opposite five points

Now $A=A_0$ and an obstruction requires $P(A)=P(B)=C$ of size
$p=d$. For $x$ the distinguished point of $Q$ we have
$P(B-x)=C$ by (1). Thus $(B-x)+w$ needs two names outside $C$.
Its disjoint partner $(A+x)+v$ is allowed and needs two names.
Consequently this partner uses some $c\in C$.

Check the all-negative facet of the incoming top cycle.
Every immediate enlargement $(A+t,B)$ has negative palette
$P(A+t)$ strictly smaller than $C$. Otherwise $(A+t)+v$ and
$(B-x)+w$ would need four names outside $C$. Here $A+t$ with
$v$ is allowed by separation of $A_0$ by $B$. Thus these
enlargements cannot contribute the facet, irrespective of their
fillings.

On the remaining enlargements $(A,B+t)$ the ordinary negative
labels come from the enlarged $B$ side. Every such chosen site
avoids the distinguished point $x$ and all of $A$. Its name
therefore differs from $c$ by comparison with $(A+x)+v$. Again
there is no contribution. This proves zero boundary, completing
the signed count. An ordinary coloring with one star at each
mark proves the upper bound.

## Paying down to two distinct marks

At $t=a+2$ the unprescribed palette has $l-7$ names. Suppose
all rows have size four and each point has exactly $1+e_y$
incidences. Reserve one unit at each of two distinct marks,
when possible. At every other point erase $e_y$ of its incident
rows, and at the reserved points erase $e_y-1$. Make all choices
in the original list. Every erased name usable at a site consumes
one of its unreserved units, even when several erasures select the
same row. Thus on sites avoiding the surviving rows the remaining
demand is one plus the number of reserved marks. The ordinary
parts of the surviving rows are disjoint. This contradicts the
theorem. For a single double mark the same numerical case requires
$a=2$, $t=4$, $l=14$. Use [two units with four rows](Upper-25-Two-Marks.md#theorem)
here. Three rows meet the double mark and there is at most one
ordinary row.

Consequently for $t=a+2$ we have $l\le3a+7$ by the incidence
count $l+a\le4t$. Equality in the old bound $l=3a+8$ required
exactly the case just excluded. Together with the
[bound for more prescriptions](Upper-25-Shortfall.md#theorem)
and the trivial $l\le3a+4$ for $t\le a+1$, this proves
**$l\le3a+7$ without a condition on $t$**. Since $l\ge14$,
every residual weight is at least three.

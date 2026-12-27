# Three units in every rank from four onwards

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge4$ and $n\ge2k$. Give the points nonnegative integral
weights of total $W\le3$. Assign every $k$-set $S$ a palette
of at least $1+e(S)$ names, where $e(S)$ is the sum of its
weights. Require disjoint palettes on disjoint sets. The
minimum number of names is
$$
                         n-2k+2+W.
$$
In particular the three units can be placed at any three
points, with or without repetitions.

Here is a version without the bound on total weight. Suppose
the weight is supported on three designated marks and the
number of names used is at most $n-2k+1+W$. Choose one name
on each site avoiding all three marks. For $n\ge2k+2$ the
number of distinct names in **any** such choice must exceed
$n-2k+4$.

The upper bound uses an ordinary Kneser coloring and one star
per unit. At $2k$ use complementary pairs and at $2k+1$ divide
the total demand by the Erdős–Ko–Rado bound to get at least
$W+\lceil(2k+1)/k\rceil=W+3$. We prove the second assertion
for all larger orders. Since at most $n-2k+4$ names would be
available at a saving when $W\le3$, this suffices for the first.

## Comparing columns

Write $m=n-3$ for the number of ordinary points and
$p=m-2k+2\ge1$. Assume that $p+2+W$ names suffice, padding as
needed. Write $O$ for the chosen ordinary names and $P(A)$ for
the names chosen on ordinary sites disjoint from the ordinary
set $A$. Suppose $|O|\le p+5$. The three marks together with
$k-3$ ordinary points demand $1+W$ names, so
$$
                |P(A)|\le p+1\qquad (|A|\ge k-3).          \tag{1}
$$

Use the [three-mark comparison](three-marks.md#what-is-needed-from-the-marked-sites).
For $|X|=k-1$ let $V_i(X)$ be the palette at $X+i$ with
the mark $i$, trimmed to $1+w_i$. For $|T|=k-2$ let $K_i(T)$
be the complement of the palette at $T$ with the other two
marks. If $X,T$ are disjoint, then
$$
        P(T)\cup V_i(X)\subseteq K_i(T),\quad
        |K_i(T)|\le p+1+w_i,\quad V_i(X)\cap P(X)=\varnothing.
$$
Thus $|P(X)\cap P(T)|\le p$. If the intersection contains
a $p$-set $C$, then $V_i(X)=K_i(T)\setminus C$.

Call disjoint $(k-1)$-sets $X,Y$ tight when
$P(X)=P(Y)=C$ has size $p$. Orient a tight pair by comparing
the two vectors $(V_i(X))_i,(V_i(Y))_i$ in a fixed total
order. The vectors differ. If equal, their entries would be
pairwise disjoint by comparing different marks on opposite
sides and would use $W+3$ names outside $C$, one too many.
Keeping one side fixed fixes the comparison since any
$(k-2)$-subset of that side determines the opposite vector.

Moreover, disjoint $(k-2)$-sets $A,B$ with $P(A)=P(B)=D$
of size $p+1$ have no tight extension. If $X,Y$ provided one,
the single name of $D\setminus C$ would occur in every entry
of both vectors by the equalities for $K_i(A),K_i(B)$.
This violates disjointness at different marks.

## Relevant faces

Use the [signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
on the $m$ ordinary points. At each relevant signed face
$(A,B)$ we need a chain of dimension $d=m-|A|-|B|$ over
$\mathbb F_2$, with boundary the sum of the chains at immediate
enlargements. Make the choices equivariantly under reversal
and take vertices at $d=0$. Use the signed complex on $O$
and one comparison symbol $*$. Permit positive names from
$P(B)$, negative names from $P(A)$ and each sign of $*$ for
which a tight extension with that comparison exists. These
permissions shrink on enlargement.

For $k\ge5$ keep just the faces having an
[alternating subsequence](Alternating-Window.md#keep-only-faces-containing-a-long-alternating-subsequence)
of length $2k-8=m-(p+6)$ in a fixed order. Relevance
persists on enlargement. The alternating count through
dimension $p+6$ forbids the required chains on at most $p+6$
symbols. At $k=4$ keep every nonempty face and use the
[final dimension argument](#the-last-ordinary-names) below
since $m=p+6$.

When either side has size at least $k$, use the ordinary
simplicial image of the subdivided cell. Label each vertex
by the chosen name of a site on one side with the corresponding
sign. Opposite labels on a flag cannot conflict by disjointness.
In particular these terms never use $*$.

On the other faces put $a=k-1-|A|$, $b=k-1-|B|$, so
$d=p+a+b$. Work in order of increasing $d$. The required
boundary is a cycle by two-step cancellation, with even
augmentation at $d=1$. **Prefer a cone to an ordinary name**
whenever the ordinary lists differ, using a name with just
one sign. Otherwise cone to $*$ if it has a single sign.
If all symbols available have both signs, it suffices that
their number be less than $d$, giving zero by dimension.

Suppose first at least one side has size at least $k-3$.
In the equal-list case there are at most $p+1$ ordinary
symbols by (1). The following checks justify all the fillings.

* For $a+b=0$ the common list has size at most $p$ by using
  a $(k-2)$-subset on one side. At equality there is exactly
  one comparison sign. Otherwise no comparison sign occurs.
* For $a+b=1$ the intersection bound again gives at most $p$,
  and the full side fixes any comparison.
* For $a+b=2$ the only possible difficulty requires a common
  list of size $p+1$ and two comparison signs. A full side
  would fix the comparison. For two $(k-2)$-sets there is
  no tight extension, as proved above.
* Otherwise $d\ge p+3$, more than the total in the equal case.

## The last ordinary names

For $k\ge5$ the only remaining relevant faces have both sides
of size $k-4$ and $d=p+6$. The only possible obstruction is
the full sphere on $p+5$ ordinary symbols and the comparison
symbol, with both signs of every symbol. In particular
$|O|=p+5$ and $P(A)=P(B)=O$. We show that the incoming cycle
omits the facet of **all $p+5$ positive names and either
prescribed sign of $*$**.

Trace a putative contribution upwards from this face through
successive immediate enlargements. A first negative addition
would lose at least four positive names by (1), so the first
addition must be positive. As long as we add only positive
points and have yet to reach a $k$-set, $P(B)=O$ while
$|P(A)|\le p+1$. Thus each such cell uses a positive ordinary
cone. Tracing through that cone removes one positive name
from the term and leaves $*$ untouched.

After one, two or three such cones a negative addition still
cannot occur. At least $p+2$ positive names remain, and the
enlarged negative side would permit at most $p+1$. But the
fourth positive addition reaches a $k$-set and hence a chain
with no $*$. This proves the omission. The incoming cycle is
zero since the only nonzero top cycle of a sphere uses every
facet. Take the zero chain, completing the contradiction.

For $k=4$ all nonempty faces were handled in the initial
construction. By [alternating parity](rainbow-pairs.md#counting-interlacing-pairs)
there must be at least $m$ symbols. At equality the sum of
chains over all singletons is the full signed sphere. Indeed
it is a cycle, and the sum over positive singletons has an
odd total on the two alternating facets, so summing also the
reversed singletons gives coefficient one at either facet.
Yet an all-positive ordinary facet with $*$ is absent from
every singleton chain by the same tracing argument starting
at the empty pair. This last contradiction proves the theorem.

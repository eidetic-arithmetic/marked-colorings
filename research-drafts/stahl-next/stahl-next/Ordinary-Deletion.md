# Two marks and a separate ordinary prescription

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $l\ge14$ points with two distinct marks $v,w$. Take one
ordinary row $Q$ and at most three further rows, called protected.
All protected rows miss $Q$ but they may intersect one another.
Allow either of these lists.

* $|Q|=4$. The protected rows have size four with at most one
  of size three instead. Each has at least two ordinary points.
* $|Q|=3$. All protected rows have size four with at least
  three ordinary points each.

Assume every ordinary six-set outside $Q$ has a five-set
containing no protected row. Give each five-set containing
**no row** demand one plus its number of marks. Give disjoint
sites disjoint palettes. The price is **$l-6$**.

In particular this prices four entirely ordinary prescriptions
of sizes $3,4,4,4$ when the triple is disjoint from the rest
and every three of the four-sets with union of size six have
a common point. The proof permits omitting every blocked site,
even those using marks. The extra row in the
[earlier argument](Upper-25-Two-Marks.md#theorem) used a mark.

## Signed cells

Let $m=l-2$, $p=m-8$, and suppose $b=p+3=l-7$ names suffice.
Choose one name $f$ on each ordinary site containing no row,
called an allowed site. Write $P(D)$ for the names chosen
on allowed sites disjoint from $D$. Use the
[deletion lists](Upper-25-Two-Pairs.md#deletion-palettes)
$$
 L(D)=
 \begin{cases}
 P(D)&Q\not\subseteq D,\\
 \displaystyle\bigcap_{x\in Q}P(D-x)&Q\subseteq D .
 \end{cases}
$$
They contain $P(D)$ and decrease on inclusion. At the step
completing $Q$, one option is to delete the new point.

Use the [signed count](Alternating-Window.md#keep-only-faces-containing-a-long-alternating-subsequence)
on the ordinary points with just $b+3=m-2$ symbols, padding
with unused symbols if necessary. Thus we need only faces
$(A,B)$ with **both sides nonempty**. Write $s=|A|+|B|$
and $d=m-s$. Over $\mathbb F_2$ assign a $d$-chain whose
boundary is the sum of the chains on immediate enlargements.
Assign vertices when $d=0$ and commute with sign reversal.
The incoming chain is a cycle by two-step cancellation, with
even augmentation when $d=1$. We will construct all these
fillings, contradicting the signed count.

Permit positive names from $L(B)$ and negative ones from $L(A)$,
never both signs of a name in a simplex. As in the
[protected-row rule](Upper-25-Two-Marks.md#the-permitted-signs),
permit $+R$ for a protected row when
$$
            R\cap B=\varnothing,\qquad |A\setminus R|\le5-|R|
$$
and likewise in reverse. All permissions decrease on enlargement.
Use a row cone first whenever a row has just one sign, using
that sign at a vertex. A double sign requires both sides to
miss the row and to have sizes at most $5-|R|$. At a clear
face, one with no permitted row, a site through one side
and avoiding the other cannot contain a protected row.
This includes sites with marks.

At a clear face with an allowed site on some side take the
[ordinary simplicial image](rainbow-pairs.md#images-of-the-dual-cells)
of the subdivided dual cell. Choose a signed label on a side
with a site, using a choice of site depending on the side alone.
Fix $x_0\in Q$. Whenever the side contains $Q$, choose its site
to omit $x_0$. Indeed we can replace $x_0$ by a missing point
of $Q$ since all other rows miss $Q$. Opposite labels on a flag
come from disjoint sites. In a nondegenerate flag of positive
names all steps add positive points, since a negative step would
repeat a label.

Elsewhere unequal lists give a cone to a name with just one
sign. With all symbols paired, the permitted complex is a
sphere. Only when the number of pairs is $d$ can the incoming
cycle obstruct filling, and then it must be the full sphere or
zero. Take zero whenever the incoming cycle is zero.

## Clear faces without a site

Every ordinary six-set contains an allowed site. If it contains
$Q$, drop a point of $Q$. At most two other points remain for
$|Q|=4$ and at most three for $|Q|=3$, too few for an ordinary
protected row. If it merely meets $Q$, any contained ordinary
protected rows lie on at most five points. Their common
intersection is nonempty if there are any, since at most two
of these five points are missed by a triple and at most one
by each four-set. The remaining case is the assumption.

Thus a side without a site on a clear face has size at most
five, and a side of size five is $Q\cup I$. A triple needing
three names with the two marks gives $|P|\le p$ on that triple.
In particular a whole triple side has this bound unless it is
$Q$. A four-set side missing some point of $Q$ has $|P|\le b-2$
by either single mark. When $|Q|=3$, it even has $|P|\le p$.
Indeed a protected four-set with three ordinary points on this
side would have a permitted sign, so any triple on the side
works. Finally for any side $U$ containing $Q$ with $4\le|U|\le5$,
$$
             |P(U-x)|\le p \quad (x\in Q).
$$
Use a triple consisting of three points of $Q-x$ if $|Q|=4$,
or two such points and one extra if $|Q|=3$.

At $s\ge7$ the only possible obstructions are therefore sizes
$54,53,44$ up to reversal. At $44$ if neither side contains
$Q$, equal palettes of size $d=p$ would leave only three
names for the four needed on $A+v,B+w$. Both sites are free
of rows. In all remaining cases write $Q\subset A$ and assume
$$
                        L(A)=P(B)=C,\qquad |C|=d .
$$
Write $E$ for the unused points. For these cases $B+t$ at
$|B|=4$ and $B+t+v$ at $|B|=3$ are free of rows for $t\in E$
by clearness. This also holds for $t\in Q$, since protected
rows miss $Q$.

## Five against four

Here $d=p-1$. For every $x\in Q$ and $t\in E$ the site
$A-x+t$ is allowed. Outside $Q$ it has at most two points
if $|Q|=4$ and at most three otherwise. All immediate
enlargements have sites. A nonzero incoming cycle would force
distinct names $c_t$ exhausting $C$ with
$$
                f(A-x+t)=f(B+t)=c_t\qquad(x\in Q,\ t\in E).
$$
Indeed the [degree calculation](rainbow-pairs.md#both-sides-full)
works with every choice of the immediate sites. Their signed
vertex map is homotopic to the flag labeling because opposite
labels on a flag still come from disjoint sites.

Each $B+x$ misses all $A-x+t$, so its name lies outside $C$.
For distinct $x,y\in Q$ the site $(A-x-y)+v+w$ needs three
names. It has fewer ordinary points outside $Q$ than any
protected row requires. It misses all $B+t$ as well as
$B+x,B+y$. Just four names lie outside $C$, so $B+x,B+y$
have the same name. The common name over all $x$ belongs to
every $P(A-x)$, hence to $C$, a contradiction.

## Five against three

Here $d=p$ and $P(A-x_0)=C$. The site $(A-x_0)+w$ needs
two names outside $C$ by the same count of ordinary points.
Its disjoint partner $B+x_0+v$ uses some name of $C$.
Every $P(B+t)$ for $t\in E$ is strictly smaller than $C$,
since otherwise $B+t+v$ and $(A-x_0)+w$ need four names
outside $C$.

Read the all-positive facet of the incoming cycle. Enlarging
$B$ cannot contribute by this strict inclusion. Enlarging
$A$ first gives flags whose positive sites all omit $x_0$
and miss $B$. They miss the name of $C$ just found on
$B+x_0+v$. Thus the facet is absent.

## Four against four

Again $d=p$ and $P(A-x)=C$ for each $x\in Q$. Now every
$L(A+t)$ is strictly smaller than $C$. Otherwise
$P(A-x+t)=C$, whereas $A-x+t+v$ and $B+w$ are disjoint
and need four names outside it. The first site is free of
rows by the count outside $Q$.

Read the all-negative facet. Enlarging $A$ gives no contribution.
The remaining flags grow only on the $B$ side and subdivide
the simplex on $E$, labeled on nonempty subsets $J$ by the
chosen sites in $B\cup J$. A face omitting $t$ uses only
names in $L(A+t)$, a proper subset of $C$. As in the
[positive simplex argument](Upper-25-One-Column.md#the-positive-simplex),
straight-line homotopy to the map on singleton labels preserves
the top coefficient. On each proper face both maps and the
homotopy miss a fixed name. A nonzero coefficient requires
a bijection $t\mapsto f(B+t)=c_t$ onto $C$.

Fix $x\in Q$. For each $t$ the site $A-x+t+v$ misses $B+w$,
which takes two of the three names outside $C=P(B)$ since
$B+w$ misses every ordinary site counted by $P(B)$. It also misses
all $B+u$ for $u\ne t$ in $E$. Thus it must use $c_t$.
But $B+x$ has its name in $P(A-x)=C$ and misses every
$A-x+t+v$, which is impossible.

## Keeping a facet absent

Call an orientation safe if no enlargement can have negative
side equal to $Q$ when $|Q|=3$. For $|Q|=4$ all orientations
are safe. Safety persists on enlargement. At every safe
size-six face we arrange to omit the facet of all $b$ positive
names. Row cones omit it automatically. At clear faces with
$|B|\ge3$ the bounds above exclude at least one name in
$L(B)$, using an actual site for a five-set not containing $Q$.

First fix the fillings at a clear $52$ face with $A\supset Q$.
They can omit every simplex on $b-1$ positive names. If
$|P(B)|<b-1$ this is automatic. Otherwise cone to a positive
name outside $L(A)$, possible since $|L(A)|\le b-3$.
Every negative enlargement has $|P(B+t)|\le b-3$.
In a positive enlargement the flag labels on the positive
side miss $B+x_0+v+w$, which needs three names. Indeed any
protected row there would already lie in $B+v+w$, contrary
to clearness. Thus no incoming term has $b-2$ positive names.

At a clear size-six face with $|B|\le2$ and an allowed site
the simplicial image suffices. Here $|B|=1$. The first
$b-2$ labels of an all-positive flag miss the mixed site on
$B$ and the last two added points with both marks. It needs
three names by clearness and safety, leaving at most $b-3$.

Without an allowed site, $|L(A)|\le b-2$. If $L(B)$ is full,
cone to a positive name outside $L(A)$. An incoming all-positive
ridge on $b-1$ names is impossible.

* At $42$ a negative enlargement excludes three names using
  both marks on its triple. The mixed site is through $B$ and
  avoids $A$, so clearness excludes every protected row and
  safety excludes $Q$. A positive enlargement either uses
  the $52$ convention or gives flags whose first $b-2$ labels
  miss both marks on $B$ and the last added point.
* At $51$ we have $Q\subset A$. A negative enlargement uses
  the $52$ convention. In a positive enlargement the first
  $b-2$ labels of such a flag miss both marks on $B+x_0$
  and the last added point. This site needs three names.
  A protected row there would still fit without $x_0$ and
  hence be possible through $B$ avoiding $A$. It cannot
  contain $Q$ since $B$ misses $Q$.

If $L(B)$ is not full the facet is already absent. These
choices are compatible with reversal, since only one side
can have size at most two at size six. Fillings at this size
exist even without safety, since one side has a list smaller
than $b-1$ whenever there is no site and no row cone.

## Completion

At sizes five and below take row cones when possible. At a
clear size-five face there are at most $b=d$ symbols. At
lower sizes without a row cone the number of symbols is at
most $d$. Equality can occur only at $22$ with the protected
triple in both signs, or $11$ with three rows in both signs.
Indeed a double sign on a four-set needs both sizes at most
one, and on a triple both sizes at most two.

At any possible obstruction choose a safe orientation. When
$|Q|=3$, either put a point outside $Q$ on the negative side
or both sides are inside $Q$ and the positive side prevents
the negative side reaching $Q$. The incoming top cycle would
need a facet with all $b$ ordinary names positive. Above this
face every filling below size six has used a row cone or zero.
A row cone can only add a row symbol. Thus the missing facet
at size six rules out this cycle, and we take zero. This
completes the contradiction. An ordinary Kneser coloring and
one star per mark give the upper bound.

# Changing anchors with four weighted points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

For all sufficiently large $k$, four designated points of arbitrary
nonnegative integer weights of sum $W$, zero weights elsewhere, and
$$
                  n\ge k+1000 k^2/\log k,
$$
the exact price of demand $1+e(S)$ on the $k$-sets is
$n-2k+2+W$. Here $e(S)$ is the weight in $S$ and disjoint sets
must have disjoint palettes.

We give a finite criterion. Take $k\ge5$, $m=n-4\ge 2k$ and $p=m-2k+2$.
Suppose $p+3+W$ names suffice. Choose one name at each ordinary
site, a $k$-set avoiding the four marks. On disjoint ordinary sides
$(A,B)$ put
$$
 a=k-1-|A|,\qquad b=k-1-|B|,\qquad d=m-|A|-|B|=p+a+b .
$$
Call a pair deep when $a,b\ge4$. Its two anchored lists consist
of the names chosen on sites containing $A$ and avoiding $B$,
and on sites containing $B$ and avoiding $A$, respectively.
At some deep pair, possibly the empty one, the two lists
are **the same set**, of size at least
$$
                              d-4.                             \tag{1}
$$


The issue in passing from [four fixed columns](Four-Columns-Strong.md#the-four-columns)
to this criterion is that comparing choices of the anchors can
itself require a comparison of the marked palettes. We use one
additional symbol only on these changes of anchor. The local
changes below apply simultaneously to the cells and their
comparisons.

## Chains and permissions

Use the [product chains and insertion identity](Three-Columns-Anchors.md#comparing-any-chain-of-anchors)
over $\mathbb F_2$ with deep anchors as just defined. Recall
the details. For an ordinary face $\sigma=(A,B)$ an anchor
$\theta=(L,M)\le\sigma$ permits positive ordinary names on
sites containing $L$ and avoiding $B$, and negative ordinary
names on sites containing $M$ and avoiding $A$. Write
$P_\theta(B),P_\theta(A)$ for these respective lists, with
the side understood. These permissions shrink under either
kind of enlargement, face or anchor. In particular, for fixed
anchor the list off a fixed side is unchanged when the other
side varies.

For every flag $T=(\theta_0<\cdots<\theta_j)\le\sigma$
of deep anchors use the ordinary lists for $\theta_0$ and
the auxiliary signs specified below. Opposite signs of a symbol
never form a simplex. We want chains $J_T(\sigma)$ of dimension
$d+j$ with
$$
   \partial J_T(\sigma)=\sum_{\rho\gtrdot\sigma}J_T(\rho)
                  +\sum_{i=0}^j J_{T-\theta_i}(\sigma).        \tag{2}
$$
Empty flags contribute zero. Require a vertex at dimension
zero and work equivariantly under swapping the sides. We use
the term *boundary cells* for the indices on the right of (2).
The two kinds of deletion in dimension cancel in pairs when
applied twice. On nonsmall faces, those with $a<0$ or $b<0$,
take the simplicial images of the subdivided dual cells times
the flag simplices exactly as in the linked construction.

On small nondeep faces proceed by increasing $d+j$.
Unequal lists give a cone, as does any auxiliary symbol in
just one sign. With equal lists of size $q$ and $c$ auxiliary
symbols all in both signs, the sphere on $q+c$ names fills
the required boundary unless $q+c=d+j$. We have $q\le p+2$
by the all-mark demand opposite a side of size at least $k-4$.
For $a+b\le2$ we even have $q\le p+1$ by splitting the marks
one and three or two and two, shrinking the sides as needed.

## A fourth symbol for flags

For each singleton flag take exactly the comparisons
$\alpha,\beta,\gamma$ of [the four-column argument](Four-Columns-Strong.md#signs-and-the-first-comparison)
with its two restricted ordinary lists. All the actual
one-mark columns $V_i(X)$, two-mark entries $M_{ij}(A)$
and complements of three-mark palettes $K_i(E)$ remain
unchanged. We call a side of deficit zero full. The strength
test and the constant-list tests use **all** deficit-two
subsets, with the orders fixed once for all anchors. The proof
for one anchor carries over. For every subset of a side
all names off the original side still avoid every actual
palette on that subset. In particular one need not retain
an anchor when reading a $K_i$ or a two-column bound.
Monotonicity within the flag's upper faces and constancy off
each fixed side give the other list properties used there.

We recall facts from that proof for use across different
anchors.

1. At two deficit-one sides with $p+1$ common ordinary names
   $D'$, complementary entries of $M$ partition the complement
   of $D'$. Either tuple and $D'$ determine the other.
   For a full extension of either side, disjoint from the other,
   each column outside $D'$ lies in every entry of its side
   indexed by that mark.
2. A $\beta$ introduction at $(0,1)$ needs both signs of
   $\alpha$ with a fixed full side. It gives the variation
   [identity (3)](Four-Columns-Strong.md#signs-and-the-first-comparison).
   In particular at a $\gamma$ introduction at $(1,1)$
   with common $p$-set $C$, all $K_1$ on the deficit-two
   subsets of each side agree, the two constants differ,
   and $\gamma$ points to the larger one. On **each** side
   there is a full extension avoiding the other side with
   columns $j\ne1$ disjoint from its own constant.
3. At a $\gamma$ introduction at $(1,2)$ with common
   $(p+1)$-set $D'$, the deficit-one side has constant $K_1$
   at least the opposite $K_1$. In a tie, every $K_j$,
   $j\ne1$, of the deficit-two side misses
   $K_1\setminus D'$, by [the comparison and (5)](Four-Columns-Strong.md#the-third-comparison-always-points-to-the-longer-side-at-12).
   The sign points toward the deficit-one side.

Allow the union of the three sets of signs over all anchors
in a flag. For a **two-anchor flag** ($j=1$) with equal ordinary
lists of size $p+1$ for the first anchor, introduce a fourth
symbol $\delta$ in the following cases, including reversals.

* At $(0,0)$ always.
* At $(0,1)$ with both signs of $\alpha$.
* At $(1,1)$ with both signs of $\beta$.

Compare the tuples $M$ on deficit-one subsets of the two
sides and point to the greater tuple in a fixed total order.
The first fact shows the tuples are independent of which
subsets are used. They differ. Indeed a tie would force the
four intersections of the entries containing each respective
mark to be disjoint, with at most one as large as the
corresponding one-mark column. This excludes a full side
whose columns avoid $D'$. At $(1,1)$ the two signs of
$\beta$ require an $\alpha$ source. At a full-full source
with $p$ common names, at least three columns on each side would
have to use the one spare element of $D'$, impossible.
The only other source uses a full side with $p+1$ common
names, already excluded. These checks use the actual
palettes and hence also work for sources at the second anchor.

Pass each sign to subfaces and to larger flags containing
the source flag as a subsequence. This gives precisely the
monotonicity for (2). In a region with equal first lists $D'$
of size $p+1$, every $\delta$ has the same $D'$ at its
source. With one side of deficit at most one fixed, its
tuple or that on any one of its deficit-one subsets therefore
fixes **all** these signs.

## Dimension checks for longer flags

Now take $j\ge1$, assume equal first lists, and use $a\le b$.
For $q<p$ no sign occurs. For $q=p$ the only possible sources
are the three first comparisons at $(0,0),(0,1),(1,1)$.
At $(0,0)$ all signs agree by the actual vectors. With a full
side fixed all $\beta$ signs agree and $\gamma$ is absent.
At $(1,1)$ all $\gamma$ signs agree by the fixed constants.
For $a+b\ge3$ dimension suffices.

For $q=p+1$ a fourth symbol gives a cone whenever $a\le1$.
In its absence, at $(0,0)$ a two-anchor flag is impossible
and all $\alpha$ signs agree anyway. At $(0,1)$ and $(1,1)$
the two-anchor rule handles both signs of the preceding
symbol, and at $(1,1)$ a $\gamma$ can only compare fixed
constants. At $(0,b)$ all $\beta$ signs agree and there
is no $\gamma$. At $(1,2)$ the only further issue is
$j=1$ with all three symbols doubled. A $\gamma$ from
$(1,2)$ would require a $\beta$ comparison at $(1,1)$
with list $D'$, since its sign away from the deficit-one
side cannot come from a full side at $(0,1)$ with a
smaller list. By [the same comparison proof](Four-Columns-Strong.md#the-third-comparison-always-points-to-the-longer-side-at-12)
this gives the constant inequality in fact 3. Every
$\gamma$ from $(1,1)$ points strictly toward the larger
constant, using the fixed deficit-two subsets. So all signs
agree. At $(2,2)$ fact 3 and the
[consistency proof](Four-Columns-Strong.md#the-third-comparison-always-points-to-the-longer-side-at-12)
give one sign of $\gamma$ across all anchors. The lists at
all $(1,2)$ introductions are the same $D'$, so in a tie
the two exclusions (5) still contradict the required
comparison at either source. All larger dimensions suffice.

It remains to take $q=p+2$, say the lists equal $D$. On
a full side $\beta$ has at most one direction and there is
no $\gamma$. The only potentially critical two-anchor case
there is $(0,3)$, where $\delta$ cannot occur since the
list off the fixed full side at the first anchor stays $D$.
For the other sides, the dimension leaves just
$$
\begin{array}{c|l}
 j & (a,b) \\ \hline
 1 &(1,2),(1,3),(2,2),(1,4),(2,3)\\
 2 &(1,2),(1,3),(2,2)\\
 3 &(1,2).
\end{array}                                                   \tag{3}
$$
We record two further checks, also used on proper extensions
of these cells.

**Two large lists on subsets.** Suppose the two sides contain
deficit-two subsets $E,F$ with all $K_i(E),K_i(F)$ containing
$D$, and all ordinary permissions
on the region are in $D$. Then no $\gamma$ occurs and, with
one deficit-one side fixed, all $\beta$ signs agree. Indeed every
column on a full extension uses $D$, by the opposite $K_i$
bound. The [two-level argument](Four-Columns-Strong.md#replacing-the-first-symbol-on-two-levels)
applies separately at each anchor. At a full-full comparison
the two spare names lie one in every column of each side.
There is no variation with a fixed full side and a fixed
anchor, hence no $(0,1)$ introduction of $\beta$. At a
$(1,1)$ comparison with $D'=D-\{u\}$ one tuple contains $u$
in all entries, the other avoids $D$ altogether, and the latter
is preferred. Thus a fixed tuple determines the direction
even as $u$ varies. This also precludes a $\gamma$ at $(1,2)$.
In particular the cases $(1,2),(2,2)$ of (3) with $j\ge2$
are immediate, since at most two or three symbols respectively
can be doubled without a cone.

**One large list at two deficit-two sides.** At $(2,2)$
even if only one side sees all of $D$ off it, at most one
direction of $\gamma$ is possible, assuming all permissions
in the region lie in $D$. For unequal constants this is
facts 2 and 3. For equal constants a sign pointing away
from the side seeing $D$ is impossible by fact 3 since
its $K_j$ would miss the spare element of $D$ despite containing
$D$.

## Replacing the fourth symbol

We describe a local computation of the desired chain at any
remaining index of (3). Write its sides as $U,V$, in the order
of (3), and choose a deficit-two subset $E\subseteq U$.
Thus the unrestricted list off $E$ contains $D$. All ordinary
permissions on boundary cells, iterated any number of times,
are in $D$. We call this the local region. A proper cell means
one reached by at least one boundary step, of either kind.

At each $\delta$ introduction in the region write the common
list there as $D-\{u\}$. Temporarily replace this sign by the
ordinary name $u$, pointing toward the side of $V$ except
under the following two simultaneous conditions, when it
points toward the side of $U$.

1. The tuple on the $U$ side contains $u$ in all six entries.
2. The $V$ side of the introduction contains a deficit-two
   subset $F$ with every $K_i(F)$ containing $D$.

Pass the ordinary additions down and to larger flags, just
as with the original sign. Use the original $\alpha,\beta,\gamma$
throughout. We check the following properties of this rule.

* At an introduction pointing to $U$, the list off every
  deficit-one subset on that side excludes $u$ by its actual
  tuple. At one pointing to $V$, the first anchor's list
  off the $V$ side of the introduction excludes $u$. When
  that side is full, even the unrestricted list off each
  deficit-one subset there excludes $u$ because every column uses
  $u$ since it avoids $D-\{u\}$ and the opposite $E$ sees
  $D$. Hence every entry of its tuple contains $u$.
* At a **two-anchor** proper cell with $a,b\le1$, any
  addition makes the enlarged lists unequal. For an addition
  of $u$ toward $U$ the list off that side misses $u$,
  and conversely for one toward $V$, by the previous check.
  Opposite additions of that very $u$ are impossible. Indeed
  with the deficit-one subsets fixed, the first condition
  is fixed. In the case of a fixed full $V$ side or a full
  extension of a fixed deficit-one $V$ side, its tuple
  contains $u$ in all entries, precluding the first condition.
  Otherwise the second condition tests the same fixed
  deficit-one side.
* In general at an affected cell equal enlarged lists must be
  $D$, since both already contain $D-\{u\}$ and one receives
  $u$. With a fixed $V$ side of deficit at most one, equality
  on a two-anchor flag thus requires an addition toward $U$.
  In that case the second condition gives the other large list
  inside this fixed side, since a source with a full $V$ side
  never points to $U$. With a fixed $U$ side of deficit at
  most one and an opposite deficit-two side, either that
  deficit-two side already sees $D$ off it, or there is an
  addition toward $U$.
* In particular equal enlarged lists are impossible at
  $(0,2)$ in either order on a two-anchor flag. For the
  full $V$ side this follows immediately. For the full $U$
  side $X$, if the opposite side sees $D$, any source has
  $u$ in every column of $X$. If there is an addition toward
  $U$, the same conclusion holds for its name $u$ by
  condition 2. Then **every** source with that missing name
  points to $U$. Every $K_i$ on an opposite deficit-two
  subset contains $D-\{u\}$ from the ordinary lists and
  $u$ from the disjoint column of $X$. But $u$ is absent
  from the list off $X$ and cannot be added there.
* For $(1,2)$ on a two-anchor flag with equal enlarged lists,
  the two-large-lists check applies except possibly with the
  deficit-one side $A$ on the $U$ side and some addition
  $u$ toward it. In that case all entries on $A$ contain
  $u$, and $E\subset A$ sees $D$. No $\beta$ points toward
  $A$. Indeed variation with a fixed full extension of $A$
  would require opposite first columns using $u$ by identity
  (3) of the four-column proof. They avoid $A$, impossible
  because all its entries contain $u$. At a comparison
  of tuples the common list would be $D-\{u\}$ since the
  list off $A$ excludes $u$. Then $A$ is weak by $K_1(E)$,
  and cannot be preferred. Hence again $\beta$ has at most
  one direction and $\gamma$ is absent.

## Computing the local comparison chains

Use alternative chains $G$ with these ordinary additions and
without $\delta$. At each proper cell $z=(T,\sigma)$ of
dimension $l=d+j$ we also use an $(l+1)$-chain $H_z$ with
the enlarged lists and the original symbols. Write $y\prec z$
for one boundary step in (2). Require
$$
  \partial G_z=\sum_{y\prec z}G_y,\qquad
  \partial H_z=J_z+G_z+\sum_{y\prec z}H_y .                    \tag{4}
$$
These are cycles to be filled by the usual cancellation.
At unaffected cells take $G=J,H=0$. The enlarged lists and
the original symbols always shrink on a boundary step.
On a two-anchor proper cell affected by the change, if lists
are equal then they are $D$. The preceding checks give the
fillings as follows.

* Up to total deficit two the lists must differ.
* At $(1,2)$ at most one symbol can be doubled without a
  cone for $G$, and at most two for $H$. At $(0,3)$ a
  fixed full side permits at most one direction of
  $\beta$ and there is no $\gamma$. Hence the same counts
  apply. These bounds give $q+c<l$ and $q+c<l+1$ respectively.
* At $(2,2)$ use the one-large-list check. At $(0,4)$
  there is no $\gamma$. Thus at most two symbols for $G$
  and three for $H$ can be doubled without a cone.
* Only $(1,3)$ remains, with its deficit-one side $A$
  on the $U$ side. We detail this case below.

The only needed three-anchor local computation is at
$(1,3)$ with equal original lists $D$. Here $A=U$ and
the list off $A$ at the first anchor is $D$. Its tuple
excludes all of $D$. Thus **every** addition throughout
this region is toward $V$, even for two-anchor subflags.
On a three-anchor proper cell with any addition, equality
would require that the opposite side on the $V$ side
already see $D$ off it, since its list is unchanged.
This is impossible at deficit at most one by splitting
marks with $A$. At deficit two the two-large-lists check
applies. With a full $U$ side there could be no such
source, since the columns of that full side would all use $u$
by the opposite deficit-two side and the source's list,
contradicting the tuple on $A$. With $A$ fixed we have
the same symbol bounds as above. With the $V$ side of
deficit three and the $U$ side full use the $(0,3)$ check.
Thus every three-anchor proper cell is covered.

## The face with deficits one and three

First consider a two-anchor cell $z$ with these deficits and
equal enlarged lists $D$, with $A$ fixed as above. We need
$G_z$ of dimension $p+5$. This argument also defines the
original $J_z$ when its original lists agree in $D$.

If $\gamma$ occurs in only one sign or is absent, use the
cone or dimension check. Otherwise the first anchor's list
off $A$ contains at least $p+1$ names (because of a source
of $\delta$, or because both original lists already equal
$D$). Any $\gamma$ pointing away from $A$ therefore comes
from a $(1,1)$ introduction at the **second** anchor with
common $p$-set $C$, fixed by $A$. Such an introduction
also precludes any addition toward $A$ anywhere above $z$.
Indeed a tuple on $A$ containing some $u\in D$ in all
entries would forbid the opposite variation exactly as in
the $(1,2)$ check above.

Remove these second-anchor $(1,1)$ introductions of $\gamma$
temporarily, including both directions. At one such source
$A,B$ let $K$ be the constant on $B$. It misses a name of
$D$. By fact 2 a full extension of $B$ avoiding $A$ has
its columns $j\ne1$ avoiding $K$ but meeting $D$ by
$K_j(E)$. Choose $v(K)\in D\setminus K$ once per constant.
This is one of the two names of $D\setminus C$. Replace
the sign by the **other** name toward $A$, and at the
two-anchor cells also allow $v(K)$ toward $B$. Pass these
permissions down as usual.

Every affected proper cell of $z$ has unequal enlarged lists.
The side $A$ stays fixed between a source and $z$. On the
second-anchor singleton, the list off $A$ stays $C$ and
the added name toward $A$ is outside $C$. At a proper
two-anchor cell the opposite side still has deficit at
most two. Take any deficit-two subset $F$ there. All
contributing constants are the same $K=K_1(F)$. Before
these new additions the list off the opposite side lies
in $K$ since no fourth-symbol addition points to $A$.
It still misses $v(K)$ after adding the other name, while
the list off $A$ receives $v(K)$.

Consequently the alternative chains and their comparisons
with $G$ on all proper cells exist by cones, with unchanged
chains and zero comparisons off the affected cells. This
is formula (4) with $J$ there replaced by $G$. At $z$
the resulting alternative boundary bounds by a cone or
dimension since only $\gamma$ toward $A$ can remain, and
$\alpha,\beta$ alone with $D$ give fewer than $p+5$ names.
All additions lie in $D$. Adding back the comparisons on
the immediate boundary cells gives the desired $G_z$.

## Consistent choices and the end of the proof

We specify how to use (4) without assuming arbitrary
choices in a sphere agree. At a top cell of a local computation
we need only $G_z$ and the $H_y$ for $y\prec z$.
Set
$$
                 J_z=G_z+\sum_{y\prec z}H_y .                 \tag{5}
$$
Its boundary is correct by (4) and two-step cancellation.
All temporary permissions have returned to the original
ones there since both original lists equal $D$.

At a two-anchor $(1,3)$ proper cell with equal enlarged lists
$D$ there are two possibilities.

* If the first anchor's list off $A$ has size $p+1$, all
  introductions of $\delta$ there use this same set and
  the fixed tuple on $A$ determines their sign. Thus $H$
  has a cone whenever affected. If unaffected use the
  original chain and zero comparison.
* Otherwise that list is $D$. All additions in the entire
  region of the cell are toward its deficit-three side,
  since the fixed tuple on $A$ avoids $D$. The opposite
  list must therefore already equal $D$. We have just
  the local computation of this very $(1,3)$ cell with
  equal original lists, including the identical replacement
  rule throughout its region. Use the choices made when
  treating it by (5), with $H_z=0$ there.

For precision, in making local computations always choose
the same fillings for identical data on a cell and its
iterated boundary, including the replacement permissions.
This can be done by fixed orders on finite chain sets with
choices paired under reversal. All proper cells of a
$(1,3)$ two-anchor computation have total deficit at most
three or singleton flags, so their comparisons were obtained
directly by (4). Thus the second instruction just reuses a
previous computation and introduces no circularity. The
same convention applies if its fourth symbol is absent.
When that symbol is absent in the original equal-$D$ case,
use $G=J$ on all proper cells and the preceding third-symbol
test at the cell itself. When its replacement changes the
permissions, first make the comparisons on the proper cells
by (4), then recover the original chain at the cell by (5).

This finishes all the local checks. Indeed at a remaining
top cell in (3), after removing $\delta$, the two-large-lists
check handles $(1,2),(2,2)$, the preceding construction
handles $(1,3)$ on two anchors, and at the other indices
$q+3<d+j$. In each case (5) gives (2). All cells used so
far have nonempty sides together, so all choices may be
made equivariantly.

Suppose now (1) fails. On every nonempty deep cell first
take its own single anchor. Allow all four auxiliary symbols
in both directions. If the two anchored lists agree, even
with these symbols there are fewer than $d$ names, so the
boundary vanishes by dimension. If not, cone to a name
in just one sign. For every other flag use the
[insertion identity](Three-Columns-Anchors.md#inserting-the-current-face)
with the current face as last anchor. This gives (2)
throughout. At the empty face the failure of (1) says that
all ordinary names together with the four symbols number
fewer than $m$. The chains for the empty anchor therefore
contradict [alternating parity](rainbow-pairs.md#counting-interlacing-pairs).
This proves (1).

## Application at logarithmically smaller orders

Set $N_0=n-k$. Every $N_0$ ordinary points see at most
$p+2=N_0-k$ names. For $N=N_0+t\le m$ the
[simultaneous deletion estimate and induction](Three-Columns-Density.md#from-simultaneous-deletion-to-the-price)
apply without change. The initial excess over $N_0-2k+2$
is at most $k-2$ as before. Thus every $N$-point restriction
has excess at most $2k$, and with an anchor of size $k-R$
and $1\le t\le R$ at most
$$
                        p+2+R/4+5t/4
$$
names are seen on sites through the anchor. When $R\le6$
the $R/4$ term can be omitted. In the deletion proof
the selected points have incidence at most $48kR/N<1$
with the reserved witnesses, so none is lost.

At a deep face assume $a\ge b$. Use the ground off $B$,
with $t=b-3$ and anchor $A$ of deficit $R=a+1$ from a
site. The bound on its first list plus four is strictly
less than $p+a+b$ when $3a-b>10$. This covers $a\ge6$
and also $(5,4)$. For $(4,4),(5,5)$ use the improvement
for $R\le6$, again giving strict inequality. This contradicts
(1). Ordinary Kneser coloring with a star for each weight
unit gives the matching upper bound.

# Three marked centers with four common leaves

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $n\ge16$ points mark six distinct points with weight one.
Suppose $n-3$ intersecting families of five-sets supply at least
$1+e(S)$ names at each five-set $S$, where $e$ counts marks.
**There cannot be three distinct marks $i$ with distinct families
$F_i$ such that every member of $F_i$ missing $i$ contains a
fixed four-set $Q_i$ missing $i$, with at least one unmarked point
in each $Q_i$.**

The $Q_i$ can coincide. The families need not be maximal and
we do not assume minimality of the cover. We use the term pencil
for all five-sets containing a specified four-set. The argument
allows the loss of a whole pencil at each of three simultaneous
erasures. It matters which erasures obstruct one another.

Write $I$ for the three centers, $T$ for the other three marks,
$U$ for the complement of $T$, $m=n-3$ and $p=m-8$. Call points
of $U$ ordinary from now on, including the three centers. Erase
the three families and the units on $I$. We have $m-3=p+5$
permanent names left, for demands $1+|S\cap T|$. Each erased
family can cause one unit of loss on its pencil. Indeed at a site
through its own center the erased unit pays for the family.

## How to remove part of a pencil

Write $L_i=Q_i\setminus T$. Use letters $a,b,c,d$ for the
**numbers** of pencils with $|L_i|=1,2,3,4$ respectively. Call
$T+E$ for a pair $E\subset U$ a top site. A pencil of the first
kind contributes a star of top pairs through a point $z$,
where $Q_i=T+z$ and $z$ was originally unmarked. A pencil of
the second kind contributes the single top pair $L_i$.

Say $i$ is free if no other erased family $F_j$ with $j\notin Q_i$
contains $Q_i+i$. At a free center we may restrict its losses to
$$
                        Q_i+t,\qquad t\in T\setminus Q_i.        \tag{1}
$$
Indeed the selecting site $Q_i+i$ has at least $1+|T\cap Q_i|$
permanent names, since every erased membership there is paid by
a center. Consider the members $Q_i+y$ of $F_i$ with $y\notin T$
and $y\ne i$. In the manner of [ordered repair](repair.md#ordered-repair)
process those permanent names one at a time. Add every still
listed site absent from the current name and remove **only those
additions** from the list. Drop every occurrence of this name
disjoint from an addition. The added sites meet one another.

A dropped site misses $Q_i$, hence contains $i$ by intersection
with the selecting site. It is outside $F_i$. Moreover, it could
not have been dropped earlier, since the addition causing its drop
was in every earlier name from the start. Thus the unused unit at
$i$ pays for the drop even with the other losses present. Every
listed site gets one new name or already has the entire selecting
list, enough for its remaining demand. This proves (1). For
$|L_i|=1$ the whole lossy pencil has disappeared.

There is one joint version we need. Suppose $Q_i=Q_j=T+z=Q$,
each of $F_i,F_j$ contains the other's selecting site, and the
third pencil has $|L_k|\ge3$. **We may remove one of the two
copies of the top star from the loss bound.** The site $T+i+j$
requires six names and retains at least four, since $F_k$ cannot
serve it. Use those names in the preceding operation on the
union of the exceptions of $F_i,F_j$, listing each site just once.
One new payment or a full palette of four suffices at each site
to leave at most one loss there. Each drop misses $Q$ and
contains $i$ or $j$. With only $i$ it misses $Q+j\in F_i$, so
$i$ pays, and likewise for $j$. With both it is outside at least
one of the two families by disjointness from an addition. Again
no site is dropped twice.

## The remaining top pairs

If any center with $|L_i|=1$ is free, apply (1) there. At most
two pencils remain. Otherwise, for each such center $i$, a
blocking $Q_j$ must fit in $T+z+i$. As $Q_j$ contains an
originally unmarked point, it is $T+z$ or has $L_j=\{z,i\}$.
Two distinct star centers $z$ cannot both be blocked by one
pair, since their erased points $i$ are distinct and originally
marked. With three stars, any star occurring just once would be
free. If there are two identical stars and the third pencil has
$|L_k|\ge3$, the joint operation applies. In this way the
remaining list, with counts renamed $a,b,c,d$, satisfies all of
the following rules.

* There are at most three pencils. If three remain and $a>0$,
  the stars all have the same center, at most one of the $b$
  pairs is away from that center, and $c+d\le1$. If also
  $c+d=1$ there is just one star.
* Let $\lambda(E)$ count the remaining stars and individual
  pairs covering $E$, with multiplicity. Its support consists
  of at most three edges, or is covered by two vertices. In
  particular it contains no four-clique and no triangle with a
  disjoint edge.
* Two disjoint pairs have total charge at most three. In every
  triple some pair has charge at most one. Otherwise all three
  pencils would have to contribute two edges each, requiring
  three stars at three different points.
* At a point other than a star center the sum of incident
  charges is at most three. With $c+d\ge1$ any star center has
  incident sum at most $m$, since then there is only one star
  and at most one additional pair.

We make one further choice when there were no stars to consider.
If there are three bases of size four meeting pairwise in two
points, normalize one by (1). With two such bases meeting in two
points and a third base of size two, do the same. The chosen
center is free, since the other four-set with intersection two
cannot fit in $Q_i+i$, and a size-two base requires two points
of $T$. A normalized size-four base stays on the list with
only the traces in (1). We use at most one repair operation
throughout.

Now **every six-set in $U$ contains a retained five-set**, where
we omit every ordinary five-set allowed to suffer loss. Only
unnormalized bases of size four can cause omissions. Three are
needed to cover the six facets, and their complementary pairs
in the six-set would have to be disjoint. This is precisely the
pairwise-intersection-two case just handled.

## Palette growth with pencil omissions

Here is the ordinary estimate we will use twice. On $N\ge12$
points properly color the retained five-sets, with disjoint sets
receiving distinct colors. Suppose omissions lie in at most
$h\le3$ pencils and $r\le N-2$ names are used. For a point $v$
let $r_v$ count names used after deleting $v$. Set
$B=\sum_v(r_v-(N-6))_+$. Then

| Conditions | Upper bound on $r$ |
|---|---:|
| $B=0$ | $N-5$ |
| $B\le3$ | $N-4$ |
| $B\le N+1$, $h\le1$ | $N-3$ |

Indeed put $r=N-6+t$. The core of a name is the intersection of
the sets receiving it. Its points are precisely those whose
deletion removes that name. Thus the sum of core sizes is at
least $Nt-B$. We need to exclude just
$$
          (t,B_{\max},h_{\max})=(2,0,3),(3,3,3),(4,3,3),(4,N+1,1).
$$
On a cycle we can suppress a name by making its core unstable,
and avoid a pencil by making its base unstable. Suppressing
$t+3$ names while avoiding all pencils leaves $N-9$ names,
contrary to Schrijver's $N-8$ bound for stable five-sets.

For $12\le N\le18$ use [the integer replay](three_pencils.py).
Enumerate sorted core sizes from 0 to 5 with multiplicities
$n_j$ and the indicated sum bound. For any
$0\le w\le\min(n_1,N-5)$, drop the points of $w$ singleton
cores, padding to $w$ points, and put $s=N-w$. We need
$$
 \binom s5\le h(s-4)+n_0 A+(n_1-w)\binom{s-1}4+
                  \sum_{j=2}^5 n_j\binom{s-j}{5-j}.
$$
Use $A=\binom{N-1}4-\binom{N-6}4+1$ by Hilton–Milner on the
original ground, capped by $\binom{s-1}4$ at $s\ge10$ by
Erdős–Ko–Rado and by $\binom s5$ otherwise. For the four cases
in order, the counts passing all these tests are as follows.

| $N$ | $2,0,3$ | $3,3,3$ | $4,3,3$ | $4,N+1,1$ |
|---:|---:|---:|---:|---:|
|12|8|0|0|2|
|13|22|0|0|5|
|14|50|0|0|7|
|15|83|0|0|8|
|16|159|3|0|19|
|17|273|1|0|18|
|18|401|1|0|20|

In each survivor the $t+3$ largest cores and $h$ four-sets
pass the [linear forest schedule](five.md#a-general-cycle-lemma)
for simultaneous suppression. Run `python3 -B three_pencils.py`.

For $N\ge19$, let $H$ count cores of size at least three. Then
$$
             3H\ge (t-2)N+12-2t-B.
$$
If $t\ge3$ this gives $H\ge t+4$. Whenever $H\ge t+4$, delete
a point in at least $t$ cores, or at least three in the
$B_{\max}=N+1$ case, by averaging. If this removes $l$ names
we need only $t+4-l$ further suppressions when positive.
At least that many large cores remain, or we can count any
vanished names as suppressed. Four triples and three four-sets,
or five triples and one four-set in the last case, pass the
same schedule. This contradicts Schrijver on $N-1$ points.

It remains to treat $t=2$, $B=0$ and $3\le H\le5$. The large
cores have total excess at least eight over size two.

* With five large cores at least two have size at least four.
  Three triples and five four-sets, including the pencils,
  pass the schedule.
* With four large cores there is also a pair core, since
  otherwise the sum is at most $N+12<2N$. The four sizes
  dominate $(4,4,4,4)$, $(3,4,4,5)$ or $(3,3,5,5)$. Each works
  together with the pair and three pencils.
* With three large cores there is no empty core and at most
  one singleton. Drop that singleton point if present. On the
  remaining $s$ points choose a pair inside each surviving core
  and each surviving pencil base. At most $s-1$ edges would
  hit every five-set. Yet taking the vertices preceding all
  neighbors in a random order gives an independent set of
  size at least $s^2/(3s-2)>4$.

This proves the estimate.

## Groups and ordinary names

Choose one permanent name on each retained ordinary site. Let
$P(A)$ consist of the chosen names on sites in $U\setminus A$
and $O=P(\varnothing)$. By comparison with $T+E$,
$$
                     |P(E)|\le p+1+\lambda(E),\qquad |E|=2 .
$$
Give each pencil of base size three or four a group symbol.
Its group contains the ordinary traces of all its possible
damaged sites, hence just $L_i$ or extensions $L_i+u$ by one
point, with only $L_i$ in the normalized case. If $b=3$ give
one of the three size-two bases a group symbol as well, for
the triples containing that pair. Write $g$ for the number of
groups.

Apply the growth estimate on $N=m-1$ points after deleting $v$.
Its budget is at most the total charge at $v$. We have
$r\le m-3=N-2$. Thus $|P(\{v\})|\le p+2$ off a point with zero
charge, at most $p+3$ off any point other than a star center,
and at most $p+4$ at a star center if $g\ge1$, since there is
then at most one ordinary pencil. With $g=0$ at most one point
can exceed $p+4$. Indeed two distinct star centers require just
two pencils, so each has charge at most $m$ and there are no
ordinary omissions.

* For $g=3$ there are no top losses and the bound $p+2$ at
  every singleton gives $|O|\le p+3$ by growth on $m$ points.
* For $g=2$ there is no star and at most one charged edge.
  Only its endpoints can exceed $p+2$, by at most one each.
  Thus $|O|\le p+4$ by growth.
* For $g\le1$ use $|O|\le p+5$ directly.

In particular $|O|+g+1\le m-1$ in every case.

## Comparing opposite columns

On a nonempty signed face $(A,B)$ of $U$, permit positive names
from $P(B)$ and negative names from $P(A)$. Permit a group's
positive sign if some trace $D$ in it satisfies
$$
                         A\subseteq D,\qquad B\cap D=\varnothing,
$$
and its negative sign by reversal. All permissions pass down
to subfaces. Since each trace is the base or extends it by one,
both signs of a group require each side to have size at most
one, and both sides to avoid the base.

For a four-set $X\subset U$ write $V_i(X)$ for the palette at
$X+i$, $i\in T$. For a triple $D\subset U$ let $K_i(D)$ be the
complement among permanent names of the palette at $D+(T-i)$.
Trim intact sites to demand. At an intact comparison with
$X,D$ disjoint,
$$
 P(D)\cup V_i(X)\subseteq K_i(D),\qquad P(X)\cap V_i(X)=\varnothing,
 \qquad |K_i(D)|=p+2,\qquad |V_i(X)|=2.                     \tag{2}
$$

In the absence of any group sign, a four-set side has every
$V_i$ intact. At a triple side only size-two bases can still
damage $K_i$, and each such base damages just one index, on
triples containing it. At most two indices can be damaged there,
by the extra group when $b=3$. On disjoint triple sides at most
three indices in total can be damaged, counting the two sides
separately.

Choose an index $1\in T$ such that **every four-set contains
a triple with $K_1$ intact**, even without any restriction on
group signs. Indeed on a four-set a size-two base spoils at
most two triples at its single index. A size-three base spoils
at most one at each of two indices. All other bases contribute
nothing. These bounds by index are uniform in the four-set,
and sum to at most six. Choose an index with bound at most two.

Suppose there is no group sign and $P(A)=P(B)=C$.

1. With sides of sizes four and three, $|C|\le p$ by any
   intact comparison in (2). With two four-sets $X,Y$, compare
   $X$ to an intact triple $D$ in $Y$ at index 1. Then again
   $|C|\le p$, and equality forces $V_1(X)=K_1(D)\setminus C$.
   Thus in equality the opposite first column is fixed when
   one side stays fixed.
2. At equality for two four-sets the first columns differ.
   Otherwise their common value, $V_2(X)$ and $V_3(Y)$ would be
   pairwise disjoint by comparing across the sides and require
   six names outside $C$, where only five exist. Allow an extra
   symbol $*$ pointing to the greater first column in a fixed
   total order, positive for the first side. Generate signs
   only at these equality pairs and pass them down to subfaces.
   While either four-set is fixed all such signs agree.
3. At two triples with $|C|=p+1$ no such equality pair extends
   the face. Indeed there are distinct intact indices on the
   two triples, since each has at least one and together they
   have at least three intact indices. If $X,Y$ extend the
   triples at equality, the single name lost from $C$ on
   extension is forced by (2) in the opposite columns at those
   two indices, contrary to disjointness.

## Why a missing sign pattern suffices

Use [the dual cells of signed faces](three-marks.md#one-extra-symbol)
over $\mathbb F_2$. For each nonempty face $\sigma=(A,B)$ of
size $s=|A|+|B|$ construct a chain of dimension $D=m-s$ in its
permitted signed complex. The complex forbids opposite signs of
one symbol in a simplex. Construct chains in increasing dimension,
respecting reversal. At dimension zero use a vertex. Otherwise
the required boundary is the sum of the chains of immediate
enlargements of the face. It is a cycle since two-step enlargements
cancel, of even augmentation at dimension one.

As in the [ordinary subdivision rule](ordinary-holes.md#a-separate-symbol-for-a-missing-site)
use retained ordinary sites to label faces containing such a site
on some side, and map their subdivided dual cells. All enlargements
are of the same kind. With no retained site on either side but a
side of size at least five, that side is an omitted five-set by
the six-set observation. Its group gives a sign in just one
direction. Whenever any symbol has only one sign, fill by coning
to it.

It remains to consider sides of size at most four, with all signs
paired. Put $q=|P(A)|=|P(B)|$. If the number of paired symbols
is less than $D$, the required boundary is zero by dimension.
For $s\ge3$ no group can have both signs.

* At $s=8$ we have $q\le p=D$. Equality gives a cone on $*$,
  and below equality there is no $*$. At $s=7$ we have $q\le p$
  and at most one sign of $*$, since one four-set stays fixed.
* At $s=6,5$ we have $q\le p+1$. Indeed at least one internal
  pair has zero charge, since we cannot cover a four-clique or
  a triangle and a disjoint edge. At six with $q=p+1$ there is
  no $*$ by the two-triple comparison or because a full side of
  size four already exceeds $p$ names. Thus the count is less
  than $D$ in both sizes.
* At $s=4$ some internal pair has charge at most one, using
  the triple bound or the disjoint-pair bound, so $q\le p+2$.
  At $s=3$ a triple opposite the empty side uses the same
  triple bound. For a pair opposite a singleton $q\le p+3$
  unless the pair charge is three. Then every star center lies
  on the pair, so again the singleton has at most $p+3$ names.
  At a pair opposite an empty side $q\le p+4$. All these bounds
  leave room for $*$.
* At $s=1$ the singleton estimates give $q+g+1\le p+6<D$.
  At two singletons the same expression is at most $p+5<D$
  if $g\le1$, using that at most one singleton can have more
  than $p+4$ names when $g=0$.

Consider the last case $A=\{x\}$, $B=\{y\}$, $g=2$ or $3$.
The only problem could be **exactly** $D=p+6$ paired symbols,
including all groups and $*$. This requires $q=p+3$ for two
groups and $q=p+2$ for three. In the former case $xy$ is the
only charged edge. In the latter no edge is charged.

The permitted complex is then the boundary of a $D$-dimensional
cross-polytope. A nonzero cycle of dimension $D-1$ must include
every facet, since facets differing in one sign have a common
ridge with just those two cofaces. Consider facets taking **all
ordinary names positive** and either fixed sign of $*$. Enlarging
$B$ by any point loses an ordinary name, since the new pair has
zero charge. Enlarging $A$ by $v$ allows a positive group sign
only if $v$ belongs to its base, and a negative sign only if it
does not. Indeed $x,y$ are outside every base, so a witnessing
trace for the positive sign must extend the base by $x$.
Consequently a nonzero required boundary needs **every**
membership pattern in the $g$ bases at points other than $x,y$.
For three groups each base must contain at least four points and
each pair of bases must meet in exactly two, since each of the
four patterns using a given base must occur and the base has at
most four points. One of these groups was normalized to a single
trace and cannot have both signs.

For two groups there is a further restriction. For any nonempty
membership pattern in the two bases, suppose at most one point
$v$ realizes it. If none does, the same facet is already missing.
Otherwise change **one ordinary name to negative**, choosing a
name of $P(A)$ absent from $P(A+v)$. This is possible since
$|P(A+v)|\le p+1=q-2$. Every enlargement of $B$ also has at most
$q-2$ positive ordinary names available, so none can give this
facet either. Thus each of the three nonempty patterns must occur
at least twice. Both bases have size four and meet in two points.
Together with the charged pair this again triggered normalization,
contradicting the two signs. In each case the boundary vanishes,
as required.

The resulting chains use at most $m-1$ symbols. This contradicts
[alternating-word parity](rainbow-pairs.md#counting-interlacing-pairs).
Indeed summing the chains at each dimension over faces alternating
from positive gives $x_D$ with $\partial x_D=(1+\tau)x_{D-1}$,
where $\tau$ reverses signs. The parity of alternating terms of
either starting sign is constant, yet $x_0$ is a single vertex
and $x_{m-1}=0$. This proves the theorem.

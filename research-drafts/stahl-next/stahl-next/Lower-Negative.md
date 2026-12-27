# Two large cores with a negative entry

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Setup

Consider a deficient four-set $X$ in a cover on sixteen points by
$7+W$ intersecting five-families with demand $1+e(S)$. Use
[the core notation](Lower-Single-Empty.md#theorem). Suppose
$m=2$ and $z\ge2$. Write $P=\{y\in Y:a_y>0\}$. Then

* the cores have sizes $45$ or $55$, with $2\le z\le3$;
* $a_y\le q_y\le2$, and $\sum_Y(q_y-a_y)=D-5-z\le1$;
* $a(Y)=7+z$.

Here $q_y$ counts cores containing $y$ and
$D=\sum_{K\in M}(|K|-1)$, as in the
[extension count](Lower-Deficient.md#a-covering-condition-on-the-cores).
If any entry is negative, the sizes must be $55$, $z=2$ and
there is a unique $v$ with $a_v=-1$, outside both cores. All
other entries are $q_y$. The cores overlap in at most one point,
since two double entries would violate the
[submodular bound](Lower-Single-Empty.md#how-many-singleton-colors-can-be-missing)
on the pair formed by those two points.

## Overlap is impossible for arbitrary weights

Suppose the common point is $d$, with $a_d=2$. Write $U=P-d$,
the disjoint union of the remaining four points of each core.
Let $R_1,R_2$ denote the two empty-core families. Pair each
four-block internally and write $p$ for a full choice of one
point per pair, with $p^*=U\setminus p$.

Each $d+p$ requires **both** empty-core colors and all singleton
families at its points. Each $w+p$ with $w\in Y\setminus P$
cannot use either empty-core color, by the requirements at
$d+p^*$. Thus all its singleton families must serve there if
$w\ne v$, and at most one can be absent for $w=v$.

As in the [one surplus point proof](Lower-Surplus.md#one-point-with-two-surplus-colors),
consider the five-sets in $p\cup X$. They cannot use either
empty-core color. No singleton family centered in $P$ can serve
without its center, by extending the $U$-part to a full choice
avoiding that center and taking the opposite choice with $d$.
The singleton families centered at $w\notin P+v$ cannot serve
at all, by $w+p^*$. This leaves $2+e(X)$ families to supply
$1+e(S\cap X)$, with the only possible help coming from singleton
families at $v$.

Label $p$ by any such family serving a five-set in $p\cup X$.
The label is unique by $v+p^*$. For adjacent $p,q$ let
$D_0=U\setminus(p\cup q)$, a triple. At $v+d+D_0$ the singleton
families available at its points number exactly the demand, and
neither larger core can help. At most one empty-core family can
serve, since the disjoint five-set $U\setminus D_0$ needs at
least one. Thus at most one singleton family can be absent. It
follows that adjacent vertices with labels have the same label.

These are precisely the hypotheses used in the
[exact palette argument](Lower-Surplus.md#exact-palettes-on-edges)
and [four-cube check](Lower-Surplus.md#the-four-cube-check).
They give the same [contradiction on the matching](Lower-Surplus.md#paying-for-the-labels).

## Disjoint cores

This case is impossible when $e(X)$ comes from point weights bounded
by a permutation of $(2,1,1,1)$ on $X$ and $e_v\le2$. In particular
these conditions hold in a [minimum-mass first failure](Lower-Cores.md#two-deleted-marks).
Thus **all entries are nonnegative** for $m=2$ in that setting.

Write $A,B$ for the two five-cores and $U=A\cup B$. At each mixed
five-set $F$ in $U$, meeting both blocks, one of $R_1,R_2$ must
serve. The complementary five-set has the same requirement. Thus
there is exactly one of the two colors at $F$, the other at its
complement, and every singleton family at a point of $F$ is
required. Take this color as a sign on $F$.

Use two internal pairs in each block and a mixed pair of the
remaining points. Each of the $32$ full choices on these five pairs
is mixed. The signs on these choices are opposite at antipodes.
Take all four-sets $T$ common to adjacent choices of opposite signs,
the [split traces](Lower-Split.md#theorem). Each trace meets both
blocks. In all that follows the sites under a trace $T$ are the
five-subsets of $T\cup X$.

As in the [split argument](Lower-Split.md#application-to-two-empty-cores),
neither $R_1$ nor $R_2$ is available under a trace, by the opposite
edge. Singleton families centered in $U$ cannot serve without their
centers, since a disjoint full choice through the center is then
available. For the remaining point $w\in Y\setminus(U+v)$, take
$w+T^*$ where $T^*$ is the opposite trace. Neither empty-core color
can serve it, by the edge at $T$, and all singleton families at its
points are compulsory. The singleton families at $w$ therefore
cannot help under $T$.

Thus the $2+e(X)$ families in $\mathcal K$ giving the two large
cores or absent from $Y$ must supply $1+e(S\cap X)$ for every
site $S$ under a trace, apart from occurrences of singleton
families centered at $v$. Call these last families labels.
There are at most four of them. Each trace $T$ sees at most one
label anywhere under it since $v+T^*$ can afford at most one
singleton absence.

**Traces meeting in three points cannot see distinct labels.**
Let $H$ be their union, a mixed five-set. For one of the traces,
say $T$, choose an endpoint $T+i$ with sign opposite to $H$.
Then $i\notin H$, and for $Q=U\setminus(H+i)$ the site $Q+v$
misses both $H$ and $T+i$. Hence no empty-core color is possible.
No five-core fits either. At most one singleton family can be
absent, proving the claim since $Q+v$ also misses every site
under either trace.

## An odd walk costs more than two colors

Call a trace free if it sees no label. A triple contained in a
free trace is also called free. For any free trace $T$, there
cannot be an odd walk in the disjointness graph of free triples
whose two ends are both disjoint from $T$.

Indeed at adjacent free triples $D,D'$ and complementary pairs
$L,L'$ of $X$ the sites $D\cup L$ and $D'\cup L'$ require
complementary palettes of $\mathcal K$. The demands sum to
$2+e(X)$ and the sites are disjoint. Along the walk this shows
that at the initial triple with $L$ and at the final triple with
$L'$ the palettes are complementary. Thus the palettes of
$\mathcal K$ on $T+x$ and $T+y$ for distinct $x,y\in X$
are disjoint, by choosing $L,L'$ with $x\in L$, $y\in L'$.
All four palettes together need $4+e(X)$ colors, impossible.

## Finite check with at most four labels

Run [the checker](lower16_negative.py) with python-sat 1.9.dev27.

~~~bash
leancap-run python3 -B lower16_negative.py
~~~

Use the [83 signings](Lower-Split.md#finite-proof), up to
permutations and swaps in the pairs. If every edge in one direction
is split, the traces there form all choices on four pairs. The
label restrictions just proved give exactly the
[four-cube argument](Lower-Surplus.md#exact-palettes-on-edges),
a contradiction for arbitrary weights. The remaining signings use
the following two tests.

* **Label constraints.** Give each trace one of five states, free
  or one of four labels. Use one Boolean per state, one positive
  clause for existence, and all negative pairs for uniqueness.
  Number nonempty labels in order of first appearance, requiring a
  trace in state $i>1$ to have an earlier trace in state $i-1$.
  If a trace has a label, each earlier trace meeting it in three
  points is either free or has that same label.
* **Weighted constraints.** For any subcollection $\mathcal C$ of
  traces, test whether all sites under them can use only $3+e(X)$
  intersecting colors at demand $1+e(S\cap X)$. When impossible,
  $\mathcal C$ must see at least two different labels. Otherwise
  $\mathcal K$ and the single label would suffice. For each label
  $i$, add a positive clause requiring some trace of $\mathcal C$
  to have a nonfree state different from $i$.

For the full collection, the weighted test is already known by the
[split theorem](Lower-Split.md#theorem). Find assignments satisfying
the label constraints so far. Start breadth-first searches in the
free-triple graph at all triples disjoint from one free trace $T$,
giving the starting triples equal parity. An edge joining equal
parities gives an odd walk. Forbid the simultaneous free status of
$T$ and the traces certifying its triples. If no such obstruction
occurs, take for $\mathcal C$ all free traces and those carrying
one most frequent label, and run the weighted test. Each time this
test gives impossibility. Both kinds of additions exclude the
current assignment and the resulting label systems are inconsistent.

For the weighted test, lift the four weights to $(2,1,1,1)$ by
adding stars. Use the eight-color encoding of the
[split proof](Lower-Split.md#finite-proof). To share clauses between
tests, retain the full disjointness clauses but activate demands
only under selected traces. One positive activation bit per trace
implies a site bit at every site under it. The site bit implies
each demand clause. At two fixed disjoint sites with total demand
seven, instead fix their colors to consecutive intervals of the
required lengths, trimming away excess there. Reuse a system only
when both sites are under selected traces. This is equivalent to
testing just the selected sites since unused sites may be left empty.

Each final label contradiction and each weighted test is checked
by a propagation replay. Glucose 4 gives proofs and MiniSat 2.2 starts
with the same clauses. For a group of weighted tests sharing clauses,
retain every nonempty addition and check it globally by propagation
under its negation, ignoring deletions. Finally check a propagation
conflict under the activation literals of **each** test. The label
replay uses no activations. An unconditional contradiction suffices
at any stage.

Of the $83$ signings, ten have a full direction of split edges.
The other $73$ need $111595$ odd-walk exclusions and $3279$
weighted tests in this replay. The $148$ weighted systems start
with $22668069$ clauses in total and check $367210$ nonempty proof
additions. The label systems have $202123$ clauses including the
exclusions and check $164059$ nonempty additions.

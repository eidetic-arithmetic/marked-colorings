# Restoring two real colors in the four-mark argument

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On $m+4$ points with $m\ge10$ let $p=m-8$. Give four designated
points arbitrary nonnegative integer weights of sum $W$, and call
the remaining $m$ points ordinary. Suppose $p+3+W$ names supply
demand $1+e(S)$ on five-sets, disjoint sets using disjoint palettes.
Choose one name at each ordinary site. Then

* **at least $p+3$ names** occur in the ordinary choices,
  although every single deletion leaves at most $p+2$,
* for $m\ge12$ there are exactly $p+3$ such names, and at least
  **two different names have three or more common points** each.
  More precisely, for each of the two names there are three
  distinct ordinary points $a,b,c$ such that deleting $a,b$
  together or deleting $c$ alone loses just that name.

This strengthens [the four-sign theorem](four-signs.md#theorem).
The first conclusion and the upper bound of
[palette growth](palette-growth.md#theorem) put every ordinary point
in the core of at least one ordinary class. All assertions concern
an arbitrary choice of ordinary names.

## A distinguished list

Keep the notation, sign rules and dual cells of [four-signs.md](four-signs.md#palettes).
We now know only $|P(A)|\le p+2$ for nonempty $A$. Fix **one**
set $D$ of $p+2$ names. We prove that, if the total number of
chosen names is at most $p+3$, there must be a pair $E$ and a
point $b$ off it with
$$
                 P(E)=P(\{b\})\ne D,\qquad |P(E)|=p+2.
                                                       \tag{5}
$$
This implies the theorem. If only $p+2$ or fewer names occur,
include them in $D$. For $m\ge12$ and $p+3$ names, apply (5)
twice, taking the first output as the second distinguished list.

Assume (5) fails. Compare first columns for $\alpha$ by putting
the names **outside** $D$ first in the order of characteristic
vectors, preferring a one to a zero. For $\gamma$ prefer a
$K_1$ containing $D$ to one that does not. Among those containing
$D$, compare the names outside $D$ in the same order as for
$\alpha$. Complete both orders arbitrarily.

The earlier rules apply unchanged when the two ordinary lists
agree and have size at most $p+1$. Indeed every extension of such
a face has both lists contained in this common list. The
[checks for equal lists](four-signs.md#filling-the-signed-faces)
are local to that face and its extensions. Unequal lists still
give a cone. We give the remaining checks.

## Where the extra name matters

Write $D'$ for a common ordinary list of size $p+2$.
This is impossible on two disjoint triples. Their palettes on
complementary pairs of marks need $W+2$ names outside $D'$, where
only $W+1$ exist. It is also impossible for a four-set opposite
a pair, by splitting the four marks one and three. By shrinking
sides, these exclusions include all larger pairs of sizes.

With a triple opposite a pair, a singleton or the empty set, no $\gamma$ can occur.
A triple would stay fixed in either rule introducing it. Any
$\beta$ must come from sizes four and three with the four-set
extending the given triple. Thus there is at most one sign of
$\beta$. There is no $\delta$ since that would require a fixed
triple or a fixed singleton with a smaller list. The same check
with a fixed four-set and opposite singleton or empty side uses
no signs at all. These cases have no obstruction by the
[sphere dimension test](four-signs.md#filling-the-signed-faces).
At total size at most two the only potential problem would require
two singleton sides and both signs of $\delta$, impossible since a
singleton would stay fixed.

There remain two pairs, and a pair opposite a singleton. We treat
the first case by changing the chains just for the calculation of
a single boundary. In the second case the choice of order matters.

## Local replacement at two pairs

Fix disjoint pairs $E,F$ with $P(E)=P(F)=D'$ of size $p+2$.
Consider **only faces extending $(E,F)$**. All ordinary names
allowed on them lie in $D'$. At any four-set $X$ extending $E$
opposite $F$ every column $V_i(X)$ uses a name of $D'$,
since $K_i(F)$ contains $D'$ and has just $w_i$ more names.

At an introduction of $\alpha$ on two four-sets $(X,Y)$ their
common ordinary palette $C$ has size $p$. Only two names $a,b$
in $D'$ are outside $C$. Each of four columns on either side
must use one. A name repeated on one side is absent on the other,
by disjointness across unequal indices. Consequently, after
ordering $a,b$ appropriately,
$$
 V_i(X)=(K_i(F)\setminus D')\cup\{a\},\qquad
 V_i(Y)=(K_i(E)\setminus D')\cup\{b\}.
$$
In particular if one four-set stays fixed, both vectors are
fixed. No $\beta$ is introduced at sizes four and three.
At an introduction of $\alpha$ on a four-set opposite a triple,
the single name of $D'$ outside their common ordinary palette
occurs in all four columns of the four-set.

There is no $\gamma$ in these faces since both its rules require
a $\beta$ from sizes four and three. No $\delta$ is possible.
Moreover at any proper extension of $(E,F)$ there is at most
one sign of $\beta$. It can only come from two triples with
equal lists of size $p+1$, and at least one triple is fixed.
Its tuple of six palettes determines the opposite tuple.

### Two choices of fillings

The original target at $(E,F)$ is contained in the signed complex
on $D'$ and $\alpha,\beta$. We want to fill the sum of the chains
on the immediate enlargements. If there are fewer than two double
signs, the cone or dimension test suffices. So assume both symbols
are present in both signs.

Make an alternative system on the proper extensions only. Keep
the ordinary lists and replace each introduction of $\alpha$
by **real names**, with the sign of the side on which they occur
in all four columns. Use both $a,b$ at two four-sets and the
single forced name at four and three. Pass these signed names
down to smaller faces as before, but use **no auxiliary symbols**.

The enlarged ordinary list on the positive side still avoids
the actual palettes on the negative trace whenever its size is
at least two. Indeed any added name occurs on a disjoint four-set
in all columns, so one may choose a mark outside the at most three
marks extending that trace. The reverse property holds as well.
In particular equal enlarged lists on two triples or on a four-set
and a pair have size at most $p+1$.

At sizes four and four or four and three, an inherited or direct
addition makes the enlarged lists unequal. On a side of size
four the added name occurs in every column and is absent from the
opposite list. If there is no addition, the original chains work
unchanged. At total size six, equal enlarged lists have size at
most $p+1$ by the preceding observation. At total size five they
have size at most $p+2$. In both cases the dimension test suffices.
Thus we have alternative chains $G_\sigma$ on all proper extensions,
taking the originals on nonsmall faces and wherever there is no
addition. Their boundary sum at $(E,F)$ is zero by dimension,
since they use just $D'$.

### Comparing the boundaries

For each proper extension $\sigma$ of total size $s$ put
$d=m-s$, the dimension of its original dual cell. Both
$F_\sigma$ and $G_\sigma$ have dimension $d$. Find a $(d+1)$-chain $H_\sigma$ with
$$
       \partial H_\sigma=F_\sigma+G_\sigma+
                        \sum_{\rho\gtrdot\sigma}H_\rho .
$$
Here $F_\sigma$ denotes the original cell image. Work in increasing
$d$ and use the enlarged ordinary lists together with the original
available symbols. The right side is a $d$-cycle by cancellation. It is one dimension
higher than the boundary used to define $F_\sigma$. We take zero
where no addition occurs.

At sizes eight and seven the enlarged lists differ whenever there
is an addition. At total sizes six and five, $\beta$ in just one
sign gives a cone. Without $\beta$, equal lists including $\alpha$
have size at most $p+2$ and $p+3$ respectively, while
$d+1=m-s+1$ is $p+3$ and $p+4$ respectively. These complexes
have no $d$-simplices, so the right side is zero. This proves
the comparison formula. Summing it over
immediate enlargements of $(E,F)$ cancels each second enlargement
twice. Hence the original boundary sum bounds in the original
target, as required. No alternative chain has to agree with the
one used for a different pair of pairs.

## The pair opposite a singleton

Suppose $P(E)=P(\{b\})$ has size $p+2$. By our assumption this
common list is $D$. There is no $\delta$ because the singleton
would stay fixed. We show **all occurrences of $\gamma$ point
toward $E$**. This suffices since the dual dimension is $p+5$.

For a $\gamma$ from two triples with common $p$-set $C$, one
triple contains $E$. Let $F$ be any pair of the opposite triple.
The variation with the four-set $Y$ on the side of $F$ fixed
gives, by [(3)](four-signs.md#detecting-a-change),
$$
                   V_j(Y)\cap (K_1(F)\setminus C)=\varnothing
                               \qquad(j\ne1).
$$
These columns avoid $C$ and have to use $D$, by comparison with
$K_j(E)$. Thus $K_1(F)$ misses part of $D$, while $K_1(E)$
contains it. The sign points toward $E$.

A $\gamma$ from a triple and a pair must have the triple on
the side of $E$, since the fixed pair sees $p+1$ on its complement.
Call that opposite pair $F$. As in the
[triple-and-pair rule](four-signs.md#a-triple-and-a-pair), there
are two $\alpha$ comparisons with fixed four-set $X\supset E$
and varying opposite four-sets $Y,Y'\supset F$, giving different
signs. Their common ordinary list $C$ has size $p$. If $K_1(F)$
misses part of $D$ we are done. Otherwise
$$
 V_1(X)\subseteq K_1(F)\setminus C,\qquad
 V_1(Y),V_1(Y')\subseteq K_1(E)\setminus C .
$$
Now $V_1(X)$ cannot use both names of $D\setminus C$. Each
$V_j(Y)$ with $j\ne1$ uses at least one and avoids $V_1(X)$.
So $V_1(X)$ contains **all** $w_1$ names of $K_1(F)\setminus D$.
If this set exceeded $K_1(E)\setminus D$ lexicographically, both
comparisons would favor $X$, by the chosen order of names.
Consequently the $\gamma$ comparison favors the triple, including
the tie case. This proves the assertion.

All cells can now be filled, choosing opposite images at opposite
faces. The ordinary names and four symbols number at most
$p+7<m$. The [alternating parity argument](rainbow-pairs.md#counting-interlacing-pairs)
gives a contradiction with no error terms. This proves (5).

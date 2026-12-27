# Four ordinary points outside a full palette

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge14$. Suppose $n-9+w_x+w_y$ names supply demand $1+e(S)$ on the
five-sets, with nonnegative weights on $x,y$ only. Write $U$ for
the $m=n-2$ ordinary points and put $p=m-8$. Choose one name
per ordinary set and keep the full marked palettes.

Every $m-3$ ordinary points see at most $p$ names by the demand
on their complement. For $m\ge9$, the [one-mark theorem](one-mark.md#theorem)
gives $D$ of size $d=m-4$ seeing $p=d-4$ names $C$. Take **any**
such $D$. Write $H=U\setminus D$, so $|H|=4$. For $P$ a pair
of $H$, let $G_P$ consist of the triples of $D$ extending $P$
to an ordinary name outside $C$.

**Every nonempty $G_P$ has a common point.** This goes in the
opposite direction from the [five-point theorem](five-outside.md#result).
The [weighted cube](weighted-cube.md#theorem) and an odd cycle
of four-sets will be the main tools.

Call a site exceptional if none of its names are in $C$. On
every cyclic order of all $n$ points two disjoint stable exceptions
are necessary. Otherwise merging the stable exceptions into one
name would give a coloring with $p+1$ instead of $p+2$ names.
Their union cannot contain both marks by counting their demands
outside $C$. In particular at least one exception is ordinary.
Every ordinary exception uses at least two points of $H$.
Every four-set of $D$ with either mark has a name in $C$, since
$D$ with that mark sees at most $p$ names plus its weight.

## A neighboring pair

Suppose $P=ab$ is robust, meaning $G_P$ is nonempty with empty
intersection. Make the [assignment at this pair](five-outside.md#two-repeated-names-at-a-pair).
Exactly two names repeat with blocks $A,B$, totaling nine or ten
points by the [weighted cube](weighted-cube.md#consequence-for-two-marked-points).
Put $V=A\cup B$ and $W=D\setminus V$. There is
[just one exceptional name](adjacent-pairs.md#one-exceptional-name)
on the triples with $P$.

Some crossing pair, say $Q=ac$, has $G_Q$ nonempty with at most
one common point. Indeed otherwise all four crossing pairs admit
at least two choices of common point. The
[four-pair prescription](nine-blocks.md#the-final-four-crossing-pairs)
then blocks all ordinary stable exceptions. Here one uses the four
ordinary outside points in place of four of the five, and the
necessity of an ordinary stable exception just proved.

Make the [assignment with at most one exemption](adjacent-pairs.md#a-single-exempt-point)
at $Q$. The counts and comparisons there apply unchanged, using
the weighted cube in place of the unweighted cube. All grounds
in those Schrijver counts are ordinary, and each has the same
size as in that argument, in terms of $d$. We use the following conclusions.

* With two repeats at $Q$ each block has size at least three.
  The two lists share a name. If equal, $Q$ is robust.
* With just one repeat the exemption exists and its block of
  size five is the only repeated block. A repeat in common with
  $P$ is excluded by the [path through the exempt point](adjacent-pairs.md#agreement-of-the-exceptional-names).
  For a different name the two proofs with [nine](adjacent-pairs.md#a-matching-on-the-common-ground)
  and [ten](paired-edges.md#neighboring-pairs-with-two-five-point-blocks)
  block points use only ordinary sets in $D\cup\{a,b,c\}$.

We show that two lists sharing just one name are also impossible.
Write $k$ for this name, $j$ for the other at $P$, $i$ for the
other at $Q$. The name $i$ is free at $P$ by the singleton test
on $D+a$. Write $K,G$ for the blocks of $k,i$ at $Q$. Put
$$
                  Y=D+a,\qquad L_0=C\setminus\{i,j,k\}.
$$

**It suffices to find disjoint four-sets $T,T'$ of $V$** such that

1. $Y\setminus T$ and $Y\setminus T'$ both see all of $L_0$,
2. neither four-set contains any of the four blocks $A,B,K,G$.

Indeed each four-set with $b$ must use $i$, and with $c$ must
use $j$. These sites have just one outside point. Now $T+x$
and $T'+y$ both need a name of $C$, and both must use $k$ by
comparison with the opposite four-set extended by $b,c$. This
contradicts disjointness.

For $|V|=10$ these four-sets are exactly those obtained by the
[three-name argument](paired-edges.md#neighboring-pairs-with-two-five-point-blocks)
on $V+a$. It uses only the two assignments up to the choice of
the disjoint four-sets.

## The odd cycle at nine

Let $|V|=9$. Of the three free names at $P$ two differ from $i$.
We will color the runs $T$ of four points of a cyclic order of $V$
by these two names, using the name of $T+a$.

Choose the order so that

* neither $A$ nor $B$ lies in a run of five,
* $K$ is in no run of four,
* if $G$ has no point of $W$, it is in no run of five, and if
  it has just one point of $W$, its other points are in no run
  of four.

Here is an explicit construction. Let $X$ be the block of $k$
at $P$. Put two points of $K\cap X$ at positions $0,4$ modulo
nine. They exist since the union fits in a five-set and the two
sizes are at least three and four. If $G\subset V$, put three
of its points at $2,6,8$. If $|G\cap W|=1$, put two points
of $G\cap V$ at $2,6$. Fill the remaining positions among
$2,6,8$ arbitrarily. These choices are disjoint from the first
pair because $G$ misses $K$. Place the remaining points of $X$
in the first available positions of $5,1,3,7$, and complete the
order. No five consecutive positions include $2,6,8$ together,
and neither of the pairs $0,4$ and $2,6$ fits in four. The
following are the possible added positions of $X$ among $5,1,3,7$,
according to how many of $2,6,8$ it has.

| Size of $X$ | 0 | 1 | 2 | 3 |
|---:|---|---|---|---|
| 4 | 5,1 | 5 | none | impossible |
| 5 | 5,1,3 | 5,1 | 5 | none |

In each case neither $X$ nor its complement fits in five
consecutive positions. For $X$ the only candidate interval is
$0$ through $4$. For its complement one can check the intervals
avoiding at least one of $0,4$ in the table.

Thus $T+a$ and $V\setminus T$ have the indicated two names in
opposite order. Both avoid $A,B$ and cannot have name $i$, which
requires $G$ on $D+a$. The runs of four form an odd cycle under
steps of four, so there are disjoint runs $T,T'$ with the same
name on $T+a,T'+a$. Then $Y\setminus T$ sees both names on
$T'+a$ and $V\setminus T$. It also sees the singleton name of
each $w\in W$ on $T'+w$. This set avoids $G$ by construction
and misses the two remaining free names by disjointness from
$T+a,V\setminus T'$. The same holds interchanging $T,T'$.
The two conditions above follow, excluding the different lists.

## Using all four outside points

We have proved that $Q$ is robust with the same two repeated
names. The [avoidance argument](adjacent-pairs.md#agreement-of-the-exceptional-names)
now shows that $G_P$ has a triple avoiding each pair of points
of $D$. Write $E$ for the single exceptional name at $P$ and
$L$ for $C$ without the two repeats.

Use the [two paths for nine block points](nine-blocks.md#which-pairs-of-a-block-can-lose-a-free-name)
or the [two paths for ten](one-mark.md#edges-and-paths-on-one-block).
Their cube hypotheses hold by the weighted cube theorem. For
clarity, these are disjoint paths in $D$, one for each repeated
name. Every set stable on the paths misses, for each repeated
name, a pair $I$ inside its block such that
$$
              (D\setminus I)\cup P
$$
sees $L$ and the other repeated name. At nine points use the
four-point subblock of the five-point block chosen to keep a
witness for the smaller block's name. At ten points any suitable
order on each block suffices.

This ground also sees $E$, by avoidance. It thus sees $p$ names.
Adding **either** remaining outside point does not increase this
number, by the $m-3$ bound. Consequently every stable set in
either of the two enlarged grounds $D\cup P+c$ and $D\cup P+h$,
where $H=\{a,b,c,h\}$, uses a name of $L$ or $E$. Indeed apply
the argument once for each of the two paths and its missed pair.

On the ordinary ground $U$ prescribe just the edge $ch$ in
addition to the two paths. Every stable set lies in one of the
two enlarged grounds. This gives at most $p-1$ names on $m$
points where Schrijver requires $p$, the final contradiction.

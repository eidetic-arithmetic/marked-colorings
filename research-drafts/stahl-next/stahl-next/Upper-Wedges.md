# Costs of closing many wedges

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp two-list inequality

Let $P$ be at least five distinct pairs on $N\ge16$ points.
Assume that each point misses at least two pairs. Let $F$ be
any family of four-sets meeting every pair. Then
$$
                         |P|+|F|\le\binom N2 .
$$
Equality is possible. Take for $P$ all pairs touching a fixed
pair and for $F$ all four-sets containing the fixed pair.

Suppose first that the maximum degree in $P$ is at most four.
Assume $F$ nonempty, so $|P|\le16$ by counting incidences at a
four-cover. For $|P|=5$ the maximum degree is at most three.
For $|P|\ge6$ take any six edges, of maximum degree at most four.
The respective samples have at most $\binom N2-5$ and
$\binom N2-16$ four-covers. Run `python3 -B upper_wedges.py`.
The [replay](upper_wedges.py) uses the [sample enumeration](cross_mixed.py)
to insert each new pair on any subset of the current support and
fresh points, identifying equal patterns under permutations of the rows.
There are 22 and 64 representatives after the degree tests. Count
four-covers by inclusion-exclusion. The remaining margin is polynomial
of degree at most four in $N$, since every sample uses at most twelve
points. Its forward differences of orders zero through four at sixteen
are nonnegative, proving the claim throughout.

Now suppose that a vertex $x$ has degree at least five. Every four-cover
contains $x$. Let $Q$ be the $d\ge2$ edges avoiding $x$, so that
$|P|\le N-1+d$. Put $A=\binom{N-2}2$.
A triple on the remaining $N-1$ points meeting two fixed edges has at
most $A+N-4$ choices. Indeed for adjacent edges use the common point
or both other points. For disjoint edges there are at most $4(N-3)$
choices. This proves the bound for $d=2$.

For $3\le d\le N-3$ there are at most $A+1$ choices. Among three
distinct edges, two disjoint edges give the preceding smaller bound,
a triangle gives $3(N-4)+1$, and a star requires the center or the
three leaves. This proves the bound also in this range.
For $d\ge N-2$, assuming again that $F$ is nonempty, some point $y$
of a triple covering $Q$ has degree at least $\lceil d/3\rceil\ge4$
in $Q$. Thus every four-cover contains $x,y$. If these two cover
$P$ the result follows immediately. Otherwise some edge misses them,
giving $|F|\le2(N-3)$ and $|P|\le\binom N2-\binom{N-4}2$.
These suffice for $N\ge16$.

### Application to three leaves

In a maximal intersecting family of five-sets let the transversal
pairs form a star of three leaves $L$ at $u$. Every member off $u$
is $L$ extended by a pair in a family $P$ on $N=n-4$ points.
The other unforced members use $u$ with a four-set disjoint from
$L$, meeting all of $P$. If the class is hard in the sense of
[the eight-list theorem](Opposite-Eight.md#theorem), then $P$
satisfies both hypotheses. For $n\ge20$ this gives at most
$\binom{n-4}2$ unforced members, in particular **231** at order 26.

## Ordinary triangles

Use maximal classes in a minimum-order, minimum-mass first failure,
with $n\ge20$. The ordinary transversal graph is simple, every triangle
has a repeated color, and the centers of two distinct meeting ordinary
Hilton–Milner exceptions differ and avoid both exceptions, by
[ordinary exchange](thirtyfive.md#four-distinct-intersecting-exceptions)
and [deletion](thirtyfour.md#which-colors-can-close-a-triangle).

Consider an ordinary-centered non-Hilton–Milner star with $t$ leaves $L$
at $u$, of which $e>0$ are ordinary. Let $j$ count ordinary Hilton–Milner
exceptions $E$ with some wedge closed by an ordinary edge of the star.
Each such $E$ contains $u$ and every leaf of the star. Indeed the
star occurs at $E$, and on exchanging $u$ for the center $x$ of this
exception it must persist at $E-u+x$. That set contains all leaves,
and $x$ is unavailable as a leaf by simplicity. This is the
[closing argument](ordinary-paths.md#triangles-by-number-of-marked-leaves).
Consequently each $E$ closes all $e$ corresponding wedges. These
exceptions are distinct, since each contains ordinary points.
Their number is at most four, and at most one if $t=4$.

There are three additional restrictions.

* The $j$ sites $E-u+x$ are **distinct exceptions of the closing star**.
  Each has its own $x$ absent from all the other sites. Thus a list of
  two or three exceptions permits at most that many $E$.
* For $t=3$ the corresponding pairs in $P$ are disjoint. They consist
  of $x$ and the one extra point of $E$ beyond $L+u$. Those extra
  points are distinct since the $E$ are. At $n=26$ a four-set can
  hit three disjoint pairs in at most $8(22-6)+12=140$ ways and four
  in at most sixteen. There exists a four-set meeting all the pairs
  of $P$ if a through-$u$ member avoiding $L$ occurs. In this case
  $|P|\le\binom{22}2-\binom{18}2=78$, giving caps **218** and
  **94** for $j=3,4$ respectively. With exactly three exceptions
  the first cap improves to **143**.
* Pack every ordinary star with at least two ordinary edges at its
  center, including the Hilton–Milner stars. Each non-Hilton–Milner
  star uses $e+j$ distinct incident edges, counting the $j$ incoming
  edges from the wedge centers. An incoming edge cannot be an outgoing
  edge at this center. Two packed stars at $u$ cannot require the
  same incoming edge. Its exception $E$ would contain $u$ and at least
  four distinct ordinary leaves. An entirely ordinary $E$ is tight at
  demand one, so cannot have a closer.


For $t=3$, if no through-$u$ member avoids $L$, there are instead
at most $\binom{22}2=231$ unforced payments, all on extensions of
$L$. In a maximal class all these extensions occur. When the leaves
are ordinary, their ordinary extensions by any pair using one of
the $j$ points $x$ already contain an ordinary edge of another
color, namely an edge joining $x$ to a leaf. They do not help
cover independent five-sets. At $m$ ordinary points charge at most
$$
     231-\binom{m-4}2+\binom{m-4-j}2
$$
unforced payments in a calculation asking for unforced payments only
on independent five-sets of the ordinary ground. Take the larger of
this cap and the corresponding cap for a class with a through-$u$
member avoiding $L$. For marked leaves take 231 in the absence
of such a member.

Finally, suppose all marks are units. An ordinary-centered three-leaf
star with all three leaves ordinary, closing even one Hilton–Milner
wedge, has **no closed wedge of its own**. The exception $E$ must
contain the center and those leaves, with just one marked point.
Its tight palette at demand two is used up by the two classes.
An edge among the three leaves would require a third class.

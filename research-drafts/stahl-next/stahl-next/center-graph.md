# Four ordinary centers force a loss or an edge

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Charging a site to four classes

Consider $n\ge12$ points with arbitrary nonnegative integral marks
of total mass $W$, demand $d(S)=1+e(S)$ and $n-7+W$ intersecting
four-families. Write $D$ for the loss and $D_X$ for the part of it
on sets meeting $X$.

**Lemma.** Let $X$ be a four-set missed by each of four specified
colors. If those colors together have fewer than $70-D+D_X$ members
disjoint from $X$, counted with multiplicity, then $X$ is deficient.

Indeed if $X$ receives $d(X)$ other colors, none of them has a
member disjoint from $X$. Delete $X$ and all $4+d(X)$ colors and
apply [the two-saving theorem](two-savings.md#what-this-gives-for-a-single-saving)
on $n-4$ points. This proves the claim.

For example, suppose $D\le26$ and $n\le17$. If each of four
distinct points of $X$ centers one of the four colors with at least
three transversal pairs there, at most $4(n-7)\le40$ members of
these colors can be disjoint from $X$. Each such member contains
all three leaves. Thus either some chosen color pays at $X$ or
there is a loss at $X$. This test uses actual membership at $X$,
since even a class with three leaves can have further members
through its center.

## The graph of ordinary Hilton–Milner centers

Take the [minimal improvement](center-loss.md#theorem) with
$D\le26$, $n\ge12$ and $W\le5$. The argument works both
with and without [smaller-trace constraints](three-loss.md#theorem).
The ordinary Hilton–Milner centers are distinct and all losses
avoid them. On these centers draw $y\to z$ when $z$ lies in the
exception $B_y$ of the color at $y$.

1. **There is no independent four-set.** Such a set $X$ would be
   missed by the four corresponding classes and each would
   have at most one member disjoint from $X$. The lemma would
   force a loss through an ordinary center.
2. **At most three exceptions survive any deletion.** Delete any set
   of these centers and their colors, leaving at least eight points.
   The exceptions still on the ground correspond to the sinks in
   the induced graph on the deleted centers. These sinks are
   independent. Thus the loss increases by at most three, and is at
   most **29**. In particular we can never reach nine by these
   deletions, since [nine costs 30](marked-nine.md#theorem).
3. **The graph is acyclic.** Now even deleting all these centers
   leaves at least ten points. Deleting the vertices of a directed
   cycle and their classes would increase loss by zero, contradicting
   the least order. The smaller-trace constraints survive because
   the deleted classes accept no smaller trace missing their own
   center.

For $W\le2$ the exact increase is the number of sinks.
Every exception $B_y$ has at least one ordinary point $v$, and
$B_y-v+y$ has the same demand and no deficit. By
[ordered repair](center-loss.md#a-forced-loss-at-each-neighbor)
its palette equals that of $B_y$, of size $d(B_y)$. So the
exception is essential. Two surviving exceptions cannot coincide
by the same equality, since the second class misses $B_y-v+y$.
This exact count also holds at $W=3$.

The bound of three gives a short second proof of
[the ten-point lower cutoff](returning-centers.md#theorem).
The triple tests there retain information about *which* payments
are needed away from the smaller ground.

# Exchanging active four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two points make the disjointness graph bipartite

Use the [three outside points](active-cube.md#three-outside-points)
setting. The ground is $Y\sqcup J$, $|J|=3$, with a proper coloring
of five-sets in which deleting any four points leaves at most $l+2$
names. Fix $l$ names $L$. A set $R\subset Y$ of size at most four
is active if $Y\setminus R$ sees $L$.

**For every active pair $R$, the disjointness graph of the active
four-sets avoiding $R$ is bipartite.** Moreover, suppose $(T,U)$
is an ordered disjoint pair of active four-sets. A step to another
such pair $(T',U')$ is allowed if

* the four sets all avoid some active pair $R$, which can change
  at every step, and
* one side stays fixed, or $|T\cap T'|,|U\cap U'|\ge3$.

**No path of steps can reach $(U,T)$.** In particular if eight
points avoid some active pair, their cyclic order cannot have all
eight runs of length four active. Slide opposite runs halfway round.

For the proof take a fixed $R$ and discard isolated vertices in
the indicated graph. On each remaining $T$ the three entries
$p_i(T)$, the names of $T+i$ for $i\in J$, lie outside $L$.
They use at most two names by applying the complement bound at
any disjoint active four-set. Denote their majority by $a(T)$.
On disjoint $T,U$, no entry on $T$ can equal $a(U)$, by choosing
a different outside point on $U$.

In each column $i$ there are at most two names throughout this graph.
Indeed delete $R\cup(J\setminus\{i\})$. If altogether there are
more than two majority names, every list is nonconstant. A constant
list would occupy a place in each column, leaving only three places
for at least two more majorities. Each nonconstant list has two
names, so all neighbors of any one vertex have the same majority
if there are three majority names. There are at most three, since
each needs a place in at least two of the three columns. This proves
bipartiteness in every case. It also proves that a move with a fixed
side preserves the **ordered pair of majorities**.

For the other move take triples $E\subset T\cap T'$ and
$F\subset U\cap U'$. If only two majorities occur they cannot
swap, by the [square argument](active-cube.md#three-outside-points).
Indeed take $i$ realizing both majorities on $U,U'$ and delete
$F+i$. The name on $E\cup(J\setminus\{i\})$ avoids both those
majorities and lies outside $L$, whereas both majorities on $T,T'$
are still visible. If three occur, deleting $F+i$ with $i$ realizing
both majorities on $T,T'$ shows their two nonconstant lists have
the same palette. Similarly for $U,U'$. Since $a(T)$ and $a(T')$
are absent from the common palette on the other side, they coincide
in the common palette on their own side. Indeed the two palettes
are two-subsets of a common three-set, since the three majorities
occupy all six column places. Likewise $a(U)=a(U')$. The ordered
pair of distinct names is therefore invariant along any path.

## A test on at most twelve points

In the [two-block setting](active-cube.md#applying-the-obstruction),
write $F=V\cup P$ with $V=A\cup B$ the repeated blocks and
$W=D\setminus V$. Call a subset of $F$ admissible if it contains
none of $A,B,P$ in full. The five-sets in $F$ that are admissible
have one of the $r=|V|-6$ free names. Here $r=3$ or $4$.

* If $K\subset F$ has size at most four and $F\setminus K$ sees
  all $r$ free names, it suffices for activity of $K$ to find
  **one** admissible four-set $T\subset F\setminus K$ for which
  $F\setminus T$ sees all $r$ free names. Indeed each $T+w$ has
  to use the name assigned to $w$. In particular two disjoint
  admissible four-sets can witness activity for each other.
* When $K$ is a pair different from $P$, even the witness is
  unnecessary. If a singleton name at $w$ disappeared on
  $Y\setminus K$, prescribe both edges from $w$ to $K$, the
  pair $P$ and one pair in each repeated block avoiding $K$.
  These fit in a linear forest since the blocks have size at least
  four. This suppresses three names on stable sets where only two
  can be suppressed, by the [same Schrijver bound](five-outside.md#two-repeated-names-at-a-pair).
* If the four-sets in a step are all in $V$, no pair $R$ is
  required. All entries $p_i$ must then be in $C$ and avoid $L$,
  so there are just two possible names. The same no-swap proof
  applies.

## Deleting a free name at nine block points

Suppose $|V|=9$. For each $x\in V$ and each perfect matching of
$F-x$ containing $P$ and an edge in each of $A,B$, **every free
name occurs on the full transversals**.

Otherwise only two names occur and, as in the
[cube of signs](active-cube.md#applying-the-obstruction), they give
opposite signs at opposite vertices. For each split edge $e$ the
set $T_e+x$ must have the missing name by comparison with the two
ends of $-e$. Thus $F\setminus T_{-e}$ sees all three free names,
and the same holds with the roles reversed. The two admissible
four-sets witness activity for each other, a contradiction.

For each free name the pairs in $V$ meeting all its admissible
five-sets form a matching. Otherwise, for two such pairs $xy,xz$,
omit $x$ and prescribe $yz$. This can be completed as required
since any block without a prescribed pair still has two available
points. No transversal could have the indicated name.

Consequently every three points in $V$ contain an active pair.
If not, each pair would miss a free name on its complement in $F$.
These must be three different names by the matching property.
But the remaining six points of $V$ include four omitting at least
one point of each block, since each block has size at least four.
With one point of $P$ they need one of those names. This also
shows that at nine block points the path test on eight points
always applies when the eight contain both points of $P$.

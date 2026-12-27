# Excluding a three-block and a five-block

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [single empty core notation](Lower-Single-Empty.md#theorem).
Suppose $z=1$, $m=2$, $|P|=8$ and $P$ splits as $A,B$ of sizes
three and five, each contained in its own larger core. This is
**impossible** for arbitrary weights, without maximality.

Thus if $z=1$ then $|P|\ge9$, by [the two four-block
case](Lower-Two-Fours.md#theorem) and the
[partition into blocks](Lower-Single-Empty.md#two-larger-cores).

## The retained colors

As in the [preceding proof](Lower-Two-Fours.md#theorem), write
$U=P$, $Z=Y\setminus U$, and $R$ for the empty-core family.
Keep in $\mathcal K$ the two colors of the larger cores, the $e(X)$
missing from $Y$, and now also **all** the singleton families centered
in $A$. This gives $2+e(X)+e(A)$ colors. Pair $X$ internally, take
one internal pair in $A$, two in $B$ and a mixed pair joining the
remaining points of $A,B$. Again work on matching sites in $X\cup U$.
The demand to be met by $\mathcal K$ and one additional color is
$$
                         r(S)=1+e(S_X)+e(S_A).
$$
We have left out the singleton families on $B$ and $Z$, with $e_u$
at $u\in B$ and $1+e_v$ at $v\in Z$. Only members of **these**
families missing their centers are called exceptions here.

Full choices in $U$ have types $22$ or $13$, recording counts
from $A,B$ in order. Triples on the matching have types $21,12,03$.
The following [rules](Lower-Two-Fours.md#what-a-singleton-family-can-do)
remain valid.

1. Members of $R$ and exceptions centered in $B$ have
   $(|E_A|-1)_++(|E_B|-1)_+\ge2$. Indeed if this fails then five
   points avoiding $E$ can be taken in $U$ with at most two from
   $A$ and four from $B$, including the center in the exception
   case. They require $R$ and all singleton families at their points.
2. For a mixed triple $D$ in $U$ and distinct $v,w\in Z$, at most
   one singleton family at the points of $D+v+w$ can be absent.
   Here neither larger core fits and $R$ is unavailable.
3. For a full choice $Q$ in $U$ and $v\in Z$, if a singleton family
   at a point of $Q+v$ is absent then $Q+v\in R$. Again neither
   larger core fits and now the singleton count equals the demand.

An exception at $S$ forces $Q+v\in R$ for any opposite full choice
$Q$ to an extension of $S_U$, with $v$ its center if in $Z$, and
any $v\in Z$ otherwise. Indeed in the latter case the center in
$B$ lies in $Q$. This follows at once if $|S_U|=4$. If $|S_U|=3$
then rule 1 gives type $03$, so $S_U$ uses all three pairs meeting
$B$. This proves the assertion by rule 3. Thus $S$ cannot use $R$.
Also there cannot be two exceptions at $S$, by rule 2 applied to a
mixed triple in $Q$ containing any of their centers in $B$, adjoining
two points of $Z$ containing any remaining centers.

Hence every site where $\mathcal K$ is short is short by just one
color and is either an $R$-site or an exception site. Join short
sites when disjoint. As before two adjacent exception sites must
have distinct exceptional families with the **same** center in $Z$,
by extending to opposite full choices and applying the preceding
forcing rule. In the graph on exception sites, all neighbors of a
vertex using four points of $U$ use the same exceptional family, by
rule 2 on a mixed triple of its $U$-part. We will not need this last
assertion for vertices using three points of $U$.

## Pairing the odd blocks

For each singleton family centered in $Z$, list all triples in $U$
of types $21,12,03$ whose union with some pair of $X$ belongs to the
family. Call the families labels. Triples with distinct labels cannot
have a common disjoint mixed triple, by rule 2. Consequently we
have the following restrictions for distinct labels.

* For two $03$ triples, their omitted pairs in $B$ are disjoint.
* A $12$ triple and a $03$ triple use complementary subsets of $B$.
  A $21$ triple and a $03$ triple use disjoint subsets of $B$.
* Two $12$ triples are disjoint. A $21$ triple and a $12$ triple
  use complementary subsets of $A$.

Indeed whenever the two triples together leave at least three
points of $U$ free with both blocks represented, we can take a
mixed triple among those points.

We can choose the pairs so **no disjoint triples with distinct
labels survive**. First decide the two internal pairs in $B$.

* If $03$ triples carry two different labels, there are exactly two
  since the sets of points in their omitted pairs are disjoint
  across labels. One label has a fixed omitted pair $J$. Use $J$
  as an internal pair, and take for the other internal pair any
  omitted pair from the second label. This kills every $03$ triple.
  It kills all $12$ triples as well, since each must use the omitted
  pair of every $03$ triple of a label different from its own.
* If all $03$ triples have one label $i$ and a $12$ triple of a
  different label occurs, all $03$ triples must be the same three
  points. Use their omitted pair and one pair inside them. This
  kills the $03$ triples and every $12$ triple outside label $i$.
* If there is one label $i$ on $03$ triples and no different label on
  $12$ triples, we are done if there is no different label on $21$
  triples, using any pairs. Otherwise a $21$ triple of another label
  uses a point of $B$ avoided by every $03$ triple. Reserve this
  point for the mixed pair and pair the rest of $B$ arbitrarily.
  All $03$ triples are killed.
* If there are no $03$ triples, at most two labels occur on $12$
  triples as their $B$-parts are disjoint across labels. If there
  are two, at least one label has a fixed $B$-pair. Use it as
  an internal pair, completing arbitrarily.

Unless already done, we now have no surviving $03$ triples and
at most one label $i$ on surviving $12$ triples. If any $12$
triple survives, use as internal pair of $A$ the complement in $A$
of its one point there. This kills every $21$ triple of label other
than $i$. In all cases the claimed property follows, since two
$21$ triples always meet. Complete the matching as specified.

## Alternating along paths

Consider walks of exception sites with endpoints using three points
of $U$ and all intermediate sites using four. Allow the same vertex
at both ends to include a cycle with a single such vertex. A walk
of this kind cannot
have odd length. The labels would alternate between two distinct
ones, by the neighbor property at every intermediate site. Also the
$U$-parts of the endpoints would extend to opposite full choices,
since consecutive full choices are opposite. This contradicts the
property just obtained.

Thus we may give the additional color to every exception site using
three points of $U$ and alternate it with recovery along the graph.
Indeed the full choices alone form a bipartite graph by opposition,
and the path property ensures compatible parities between all the
prescribed vertices. Isolated vertices may all take the additional
color. Every exception site $S$ chosen for recovery has $|S_U|=4$
and a neighboring exception site. In particular $S_U+v\in R$
for some $v\in Z$, by the forcing rule at that neighbor. No
$R$-site can be disjoint from $S$, since it would miss $S_U+v$ too.

Give the additional color also to isolated $R$-sites, and recover
all other $R$-sites. The sites chosen for recovery are independent,
and each has an exception neighbor.

## Moving the colors

Let $T$ require recovery, with exception neighbor $S$. Extend their
$U$-parts to opposite full choices $Q,P_0$ respectively, so that
$Q+v\in R$ by the forcing rule at $S$. When the exception at $S$
has center $u\in B$, $T$ must be an $R$-site. Then $u\in T_B$,
since $u\in Q$ and either $T_U=Q$ or $T_U$ has type $03$ and
contains every point of $B$ in $Q$. Replace a point of $T_B$ by
$v$, keeping $u$ in this case. There is always such a point, since
an $R$-site has at least two points of $B$.

At the resulting site $T'$ rule 1 excludes $R$ and exceptions
centered in $B$. An exception at $w\in Z\setminus\{v\}$ would
force $P_0+w\in R$ by rule 3, disjoint from $Q+v$. The exceptional
family of $S$ is absent at $T'$ although its center belongs to $T'$.
Thus at most $e(T'_B)+e_v$ of the omitted singleton families can help.
The colors of $\mathcal K$ at $T'$ supply $r(T)$ since we kept all
points of $T_X$ and $T_A$. Move these colors to $T$, which is safe
as in the [preceding proof](Lower-Two-Fours.md#recovering-a-unit-from-a-neighbor).
This meets every demand, contrary to [ten losses](ten-losses.md#theorem).

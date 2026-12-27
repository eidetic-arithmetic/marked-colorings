# An odd cycle of four-sets forces a triangle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use a family of active traces closed under taking subsets and
[palettes on five marked points](five-blocks.md#theorem) of
arbitrary nonnegative integer weights totaling $W$, with $W+3$
available names. Form a graph on the active four-sets by joining
two when their intersection has size **at most one**.

**Each component is bipartite or contains a triangle.** More
precisely there is no simple odd cycle of length at least five,
even with chords. In particular if the graph is not bipartite
there are three disjoint active triples, one disjoint from an
active four-set. Indeed, from each of the three four-sets in a
triangle take a triple avoiding the next cyclically.

Consequently in the [two-name alternative](turn-palettes.md#consequence-for-the-two-name-alternative)
the active four-sets for the indicated pair of names are the
union of **two 2-intersecting families**. The assertion concerns
all four-sets for that list, even those with just one or neither
of the two names. A triangle was already excluded by the
[three-triple argument](five-bridges.md#theorem).

We prove the graph assertion by extending the
[choice of palettes at turns](turn-palettes.md#the-general-selection-lemma).
At a four-set the two triples avoiding the previous and next
four-sets can be different. We will be able to pass between them
even when there is no corresponding path of exchanges.

## A three-color obstruction

Let $X_0,\ldots,X_{s-1}$ be distinct four-sets in cyclic order
with successive intersections of size at most one, $s$ odd and
at least five. Use the triples and pairs contained in these
four-sets. There is no coloring of the triples with three colors
such that

* disjoint triples have distinct colors,
* for each pair the triples avoiding it use at most two colors.

Indeed let $S_X$ be the colors on the four triples in $X$.
An opposite triple in the next four-set avoids $X$, so $S_X$
has size one or two. For neighbors $X,Y$ a triple in $X$ avoiding
$Y$ is disjoint from **all four triples** in $Y$. Its color lies
in $S_X\setminus S_Y$. Interchanging the sets gives a color in
$S_Y\setminus S_X$ as well.
The color sets at distance two have union of size at most two,
since a pair in the intervening four-set avoids both.

If no $S_X$ is a singleton, the color sets agree at distance
two, impossible on an odd cycle. If $a$ is the only color on
singletons, each stretch between consecutive singletons begins
and ends with the pair of other colors. Throughout that stretch
the two-element sets agree at distance two and differ at
distance one. Thus each stretch has an odd number of intervening
vertices and the cycle has even length.

Suppose two singleton sets occur, at $H_a,H_b$ with different
colors $a,b$. No $X$ can use $\{a,b\}$. Otherwise its disjoint
opposite triple has the third color $c$. For each pair $F$ in
$X$, this triple avoids $F$. So $F$ must lie entirely in $H_a$
or entirely in $H_b$, since otherwise each has a triple avoiding
$F$. This forces $X=H_a$ or $X=H_b$. Indeed a point missing from
each, if distinct, gives an uncovered pair, and a point missing
from both does so too. The same argument shows that if $H_c$
also occurs then the two neighbors of $H_c$ are $H_a,H_b$:
every pair in either neighbor misses a triple of $H_c$. Applying
this cyclically would give a cycle of length three. Thus the
possible color sets are
$$
                \{a\},\ \{a,c\},\qquad \{b\},\ \{b,c\}.
$$
Within either of these two groups the sets are comparable, so
neighbors are in different groups. This again precludes odd length.

## A walk of triples

Suppose the four-set graph has such an odd cycle. Work just
with the pairs and triples contained in its four-sets. For
each edge $XY$ choose a triple of $X$ avoiding $Y$ and a triple
of $Y$ avoiding $X$. These give an edge of disjoint triples.
At each $X$ join its two chosen triples by two edges of
disjointness through a triple of the preceding four-set avoiding
$X$, using the one just chosen on the preceding edge. Allow
repetitions. We obtain a closed walk $B_t$ of odd length $l=3s$
with consecutive triples disjoint. Every $B_t$ avoids at least
one of the four-sets, and each four-set is avoided by some $B_t$.

Consider any one column $I$ of the
[selection lemma](turn-palettes.md#the-general-selection-lemma).
Write $d=d_I$, $M=M_I$, $K=K_I$. At index $t$ include in a
collection $\mathcal D_t$ **all triples of the cycle four-sets
disjoint from $B_t$**. In particular this includes both
$B_{t-1}$ and $B_{t+1}$ and the four triples of some four-set.
The union of the entries on $\mathcal D_t$ has size $d$ or
$d+1$ since it lies in $K(F)$ for each pair $F\subset B_t$.
In the latter case call $t$ varying, write $K_t$ for the union,
and call $B_t$ a root for that list. In particular
$$
      |D\cap B_t|\le1\ \Longrightarrow\ M(D)\subset K_t
                 \qquad(t\text{ varying}).                     \tag{1}
$$

## The lists have a common base

For different varying lists the roots meet in at most one
point by (1). Each root's entry therefore lies in every other
list. As in the [intersection argument](triple-lifts.md#intersections-of-lists),
when there are at least two lists they have a common $d$-subset
unless there are precisely three of the form
$$
                  P+\{b,c\},\ P+\{a,c\},\ P+\{a,b\},
                  \qquad |P|=d-1 .                              \tag{2}
$$
To detail the two-list case, read the indices in steps of two,
which visits every index. Consecutive collections share a triple.
Between consecutive different varying lists the intermediate
collections are constant, giving a shared $d$-subset. With three
or more lists any two share the entry of a third root. With four
or more every three share the entry of a fourth, so the first
two determine the common base. With exactly three, failure of a
common base forces the third to take both differences of the
first two and omit a single element of their intersection.

In (2) every triple of every $X$ has entry contained in some
list, by following the same sequence of collections and noting
that they cover all the triples. Label each triple by the first
of $a,b,c$ in its entry in a fixed order. Every triple carrying
$a$ meets a root for the list missing $a$ in at least two
points by (1), and likewise for $b,c$. Hence disjoint triples
have different labels. For each pair $F$ the entries avoiding
it are $d$-subsets of $K(F)$ of size $d+1$. Their first labels
take at most two values, since only the first label available in
$K(F)$ can be skipped before a label is taken. This contradicts
the three-color obstruction.

## Excluding two different constant records

In a column with multiple lists let $P_I$ be their common
$d$-subset. Record zero for an entry equal to it and otherwise
record the extra name. Each $\mathcal D_t$ uses at most one
nonzero record. Disjoint triples cannot have the same nonzero
record, by (1) for a list missing that extra name. Also some
two consecutive $B_t$ have record zero. Indeed on the pairs
$(B_t,B_{t+1})$ in steps of one, alternating which position
moves gives a reversal after $l$ steps. With two extra names
$x,y$, avoiding two zeros would separate $(x,0),(x,y),(0,y)$
from their reverses. With at least three lists, changes require
a zero stationary record since that root entry lies in all
other lists. In either case the [two-zero argument](turn-palettes.md#a-column-with-several-lists)
applies.

We claim there cannot be two four-sets $H_x,H_y$ constant in
different nonzero records $x,y$. Suppose there are. Every
four-set $X$ disjoint from a triple of record zero must then be
$H_x$ or $H_y$. Indeed every pair in $X$ has list containing
$P_I$ and cannot also have both $x$ and $y$. Its two points
must lie together in $H_x$ or $H_y$ as in the three-color proof.

No four-set is constant in zero. If one were, its two neighbors
would have to be $H_x,H_y$.
Every pair in a neighbor of $H_x$ misses a triple in $H_x$
so its list contains $x$. It cannot also contain $P_I$ and $y$.
Consequently that neighbor is the zero four-set or $H_y$.
The same argument works for $H_y$. This forces a three-cycle,
impossible.

If there are at least three lists, a varying collection has
a root of record zero. So every four-set is constant in record.
Indeed one with different records would belong in full to such
a varying collection, so would have to be $H_x$ or $H_y$.
Since every $B_t$ belongs to a four-set, this contradicts
the two consecutive zero records.

With just two extra names $x,y$, assign to each
four-set the one nonzero record occurring on it. If consecutive
four-sets receive $x$ then their two chosen disjoint triples
cannot both have record $x$. One has record zero. The opposite
four-set must therefore be $H_x$ (its nonzero record is $x$).
But a triple of the other four-set carrying $x$ avoids some
triple of $H_x$, impossible. Similarly for $y$. This gives a
two-coloring of the odd cycle and proves the claim.

## Selection and contradiction

For column $J$ let $A_J$ be the union of the intersections of
its entries on $B_t,B_{t+1}$. In a multiple-list column we have
$P_I\subseteq A_I$ by the two consecutive zero records. For
neighboring columns $I,J$ we have $P_I\cap A_J=\varnothing$.
Indeed if a name in $P_I$ is used at both $J$ entries on an
edge of the walk, every $I$ entry in the two corresponding
collections omits it. Each collection has one nonzero record,
and they are different since the collections include the two
disjoint triples in reverse order. Each contains all triples
of a four-set, contrary to the claim.

Without multiple lists, the entries on the walk use at most
$d_I+1$ names by the same propagation in steps of two. Thus
[choosing the remaining columns](turn-palettes.md#choosing-the-remaining-columns)
applies verbatim. It gives palettes $P_I$ disjoint on adjacent
columns, every chosen name used somewhere on the walk, and
the same extra name on $B_{t-1},B_{t+1}$ whenever both entries
differ from $P_I$.

Now specialize to the ten marked pairs with disjointness as
adjacency, using the [lists at pairs](five-blocks.md#pairs-that-exclude-one-label).
The [propagation on an odd walk](turn-palettes.md#five-marks-and-arbitrary-weights)
fixes nine columns and contradicts the palette at a single mark
on a four-set disjoint from $B_t$. Such a four-set is available
at every $t$. This proves the theorem.

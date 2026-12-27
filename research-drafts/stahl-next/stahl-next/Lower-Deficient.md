# Deficient four-sets at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On sixteen points $V$ with arbitrary nonnegative integer weights
$e_i$ of sum $W$, suppose $7+W$ intersecting families cover five-sets
to demand $1+e(S)$. Let $c(X)$ count families all of whose members
meet $X$. Call a four-set $X$ **deficient** if $c(X)=e(X)$.
For maximal families there are at least **126** deficient four-sets.
For every deficient $X$, with or without maximality,
restrict to $Y=V\setminus X$ and take the core (common intersection)
of each nonempty restriction. **Some such core has size four
or five.** The last three-triple possibility in the numerical
bounds below is excluded by [a matching on twelve points](Lower-Three-Blocks.md#twelve-retained-points).

If the original families are maximal, the size of each such core
is exactly the number of extensions $X+y$ in its original family.
Indeed $X+y$ meets every member if and only if $y$ belongs to the
core. In particular there is always a choice of a new color with
four or five extensions at every deficient four-set.

## A trace count in every order

More generally let $n\ge10$ and take any $n-9+W$ **maximal**
intersecting five-families. At rank four take, for each family, all
four-sets meeting every one of its members. These form an intersecting
class. Indeed every five-set extension of any such four-set is in
the original family. Disjoint four-sets would admit disjoint extensions.
Therefore the [third saving at rank four](Multiple-Loss.md#theorem)
gives
$$
                   \sum_{|X|=4}(1+e(X)-c(X))_+\ge126 .
$$
At sixteen [the trace bound](Lower-Cores.md#theorem) $c(X)\ge e(X)$
under the covering hypothesis makes this a count of deficient
four-sets. Maximality matters in the trace construction. A single
five-set, for example, can meet two disjoint four-sets.

## A covering condition on the cores

Fix a deficient $X$. There are $7+e(Y)$ nonempty restrictions.
Write $M$ for the multiset of cores of sizes $t\ge2$, $z$ for the
number of empty cores, and $s_y$ for the number of singleton cores
at $y$. Let $q_y$ count cores of $M$ containing $y$. By the demand
on $X+y$ we have
$$
       r_y=s_y+q_y-1-e_y\ge0,\qquad
       \sum_{y\in Y}r_y=D-5-z,\qquad
       D=\sum_{K\in M}(|K|-1).
$$
For every seven-set $B\subset Y$,
$$
         \sum_{K\in M} (|K\cap B|-1)_+ \ \ge\ 1+r(B).
$$
Indeed $S=Y\setminus B$ can use at most
$z+s(S)+\#\{K\in M: K\subseteq S\}$ families. Substitute the
formulas for $s$ and $\sum r$ and compare with $1+e(S)$.
Thus the graph formed by the cliques on the cores has independence
number at most six, or equivalently vertex cover number at least
six. In particular $D\ge6$, with equality only for pairwise
disjoint cores in $M$. If two overlap, one can cover both cliques
using their shared point and saving one point overall.

Also $z\ge1$. Otherwise replace each class by a star on any point
of its core. The center counts minus weights sum to seven. Their
five smallest entries must sum to at least one, requiring at least
eight in total.

## Pair and triple cores

Suppose all cores have size at most three. Write $a,b$ for the
numbers of pairs and triples. By Erdős–Ko–Rado and total demand,
$$
           210a+294b\le7\binom{11}4-\binom{12}5=1518
$$
since pair and triple cores permit at most 120 and 36 members
respectively. By the [four-list bound](Lower-Four-Lists.md#theorem),
if $a+b\ge4$ then $b\le2$ and the matching number of the pair
graph is at most $3-b$.

If $b=0$ or $1$, this matching bound holds also when $a+b<4$.
Group the pair cores greedily into groups of two incident edges,
leaving at most $3-b$ ungrouped edges. Each group takes just one
point to cover. Thus the cover number of the whole graph is at
most
$$
              \left\lfloor (a+3-b)/2\right\rfloor+2b.
$$
This is at most five since $a\le7$ for $b=0$ and $a\le5$ for $b=1$.

For $b=2$ we need $a\ge2$ by $D\ge6$. The pairs are mutually
intersecting. To need two cover points they must give a triangle,
possibly with repeated edges. Each triple must be disjoint
from the triangle and from the other triple, since any shared
vertex would permit a saving in the cover. Choose one class for
each edge of the triangle. Take a perfect matching containing one
of these edges and an edge in each triple. On sites taking at most
one point per matching edge, the two triples and the chosen edge
give no coverage. The classes on the other two edges of the
triangle have disjoint supports here, since a common site would
contain the chosen matching edge. Replace both classes by the
single star on their common vertex. This saves four classes in
all, contradicting [ten losses](ten-losses.md#theorem).

This leaves $b=3$, $a=0$, so $D=6$. The [three-block
matching](Lower-Three-Blocks.md#theorem) excludes this case using
the equality conditions below.

## The equality profiles

More generally, if $D=6$ we have $z=1$ and $r=0$. The disjoint
cliques in $M$ have union $U$ and $s_y=e_y$ for $y\in U$. Thus
the empty-core family must contain every five-set on $U$ which
contains no whole clique of $M$. An original member $F$ must meet
all such five-sets, hence
$$
                 \sum_{K\in M} (|F\cap K|-1)_+ \ge 2 .
$$
Indeed the largest subset of $U\setminus F$ avoiding whole cliques
has size $6-\sum_{K\in M}(|F\cap K|-1)_+$. There are at most three
cliques, since any four disjoint cores contradict the four-list
bound. Counting these compatible members gives the following preliminary
bounds on the size of the original family. [Pairing disjoint
types](Lower-Blocks.md#theorem) sharpens them respectively to
606, 444, 606, 444 and 291.

| Core sizes in $M$ | Upper bound |
|---|---:|
| 3, 5 | 924 |
| 4, 4 | 840 |
| 2, 2, 5 | 798 |
| 2, 3, 4 | 609 |
| 3, 3, 3 | 504 |

To reproduce a row, sum
$\binom{16-|U|}{5-\sum i_K}\prod_{K\in M}\binom{|K|}{i_K}$
over $0\le i_K\le |K|$ with $\sum i_K\le5$ and
$\sum(i_K-1)_+\ge2$.

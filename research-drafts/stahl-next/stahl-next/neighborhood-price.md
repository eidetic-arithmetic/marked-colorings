# Independent sets seen from one vertex

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

At eighteen points a strict improvement below 27 is impossible
at mass zero or one under the minimality hypotheses below. For
higher masses use the [corrected bounds](radius-core.md#residue-three). The argument also applies to the constrained
leading coefficient at residue three. For the distinction between
this reduction and zero extension of marked finite-order optima see
[completing traces](outside-points.md#an-explicit-bound-at-rank-four).

We use the existing [order and mass bounds](radius-core.md#residue-three)
and [order 19 exclusion](endpoints.md). Here we treat mass zero and mass one. Fix a palette with loss at most 26, first
minimizing loss and then order and mass among the admissible smaller
inputs. Here one can require the new weights to fit below a given
input under an injection. Every change below that reduces order or
mass preserves this requirement. No class can be contained in a star.
Enlarge all classes to maximal intersecting families.

The point of the argument is that a pair meeting every member gives
an edge with information about **common neighbors**. An estimate using
only the number of edges loses that information.

## An edge price with common-neighbor bounds

For a graph $G$ of order $m$ write $I_j$ for its number of independent
$j$-sets. Suppose its edges are supplied by a list of oriented pairs,
allowing repetitions. Each supplied $u\to v$ comes with a number $t$
such that
$$
 |N(u)\cap N(v)|\le d(u)-t.
$$
One can always use $t=1$. If $u$ has an independent neighborhood
subset of size $s$ containing $v$, one can use $t=s$.

For $p\ge0$ write $B(a,p)$ for the minimum of $12I_3+p|E|$ over
disjoint unions of cliques on $a$ points. This is a lower bound for
all graphs, by the [cloning argument](../stahl-four/pair-prices.tex)
applied to triples. In the complement, group vertices with identical
open neighborhoods. Two distinct groups without an edge between
them contribute affinely in their two sizes, since a clique uses at
most one vertex of their union. Transfer their combined size to one
of the two types without increasing the objective. Repeating gives
a complete multipartite complement.

**Lemma.** Choose $p,y,q,A$ such that every edge bill below is
nonnegative and, for $0\le d<m$,
$$
 B(m-1-d,p)+qd-pd(y-d)_+\ge A.
$$
Then
$$
 48 I_4(G)\ \ge\ mA-\sum_{u\to v}\big[2q+p(m-y-t)\big].
$$

**Proof.** First choose just one occurrence of each edge. Let $H_x$
be induced on the nonneighbors of $x$ other than $x$ itself.
Summing $I_3(H_x)$ counts every independent four-set four times.
An oriented edge $u\to v$ belongs to exactly
$m-d(u)-d(v)+|N(u)\cap N(v)|$ of these graphs, at most $m-d(v)-t$.
Replacing $d(v)$ by $y$ in this upper bound costs at most
$(y-d(v))_+$ per incoming edge and there are at most $d(v)$ such
edges. Thus
$$
 \sum_x |E(H_x)|\le
 \sum_{u\to v}(m-y-t)+\sum_v d(v)(y-d(v))_+ .
$$
Apply the defining inequality for $A$ at each $x$ and sum. The last
sum cancels and $\sum d(x)=2|E(G)|$. Reinstating repetitions only
increases the bill. This proves the lemma.

## Class data at eighteen

Draw all pair transversals of the classes. Maximality forces every
four-set through such a pair. Use the [pair profile
lemma](../stahl-four/pair-prices.tex) and [local allowances](four.py).
Type $s$ represents $s$ pairs forming a star, with $s=0$ for no
pairs. Type 5 represents a triangle. Write $L_v(s)=\binom{v-1}3-
\binom{v-1-s}3$. For $s=0,\ldots,4$ the upper bounds $R_s$ on
members through no pair of the class are respectively
$$
 165,\ 110,\ 51,\ 14,\ 1.
$$
Total size is at most $C_s=L_{18}(s)+R_s$. A triangle has
$R_5=0$ and $C_5=C_3$. Type 4 has just one exceptional four-set
away from the center, namely its four leaves. The local bounds
here concern just one maximal family and are independent of the
loss budget.

## No marks

For any star of pairs its leaves are independent in the whole graph.
Otherwise every member missing its center contains a pair forced by
another class. Replacing the class by its full star would drop no
needed membership. We could then remove its center and that star.

Orient each star outwards with $t=s$ and price each triangle edge
at $t=1$. Use $(m,p,y,q,A)=(18,97,4,500,4925)$. For types 0 through
5 the total edge bill of the class plus $48R_s$ is bounded by
$$
 7920,\ 7541,\ 6776,\ 6873,\ 7928,\ 6783.
$$
Independent sets can be served only by members counted in $R_s$.
Hence the loss in this reduced case is at least
$$
 \left\lceil(18\cdot4925-11\cdot7928)/48\right\rceil=31.
$$
This is a first-failure argument. A palette admitting a star
replacement need not satisfy the numerical bound 31.

## One marked point

Let $z$ be the mark and $U$ the other 17 points. No pair through
$z$ belongs to two classes by [mark erasure](layers.md#erasing-a-mark-without-increasing-any-loss).
Otherwise the unmarked case just proved applies after erasure. Take
$G$ to be the graph of pair transversals within $U$. For each class
record its type $s$ and the number $a$ of its pairs inside $U$.
The remaining $g$ pairs of that class meet $z$. The possibilities
for a star are $a=s$, $a=s-1$ if $s>0$, or $a=0$. For a triangle
they are $a=3$ or 1.

Let $e=\sum a$, counting repetitions, and let $h$ count classes with
$(s,a)=(4,4)$. The four unmarked leaves of each of these classes
must still be independent. Indeed its only exception has demand one,
so a forced pair there would make replacement by a star harmless.
Use $t=4$ on these stars and $t=1$ elsewhere. Each of the following
rows gives a lower bound on $I=I_4(G)$ by the lemma.

| $p$ | $y$ | $q$ | $A$ |
|---|---|---|---|
| 76 | 3 | 445 | 3914 |
| 80 | 4 | 374 | 3602 |
| 84 | 3 | 468 | 4152 |

Specifically $48I\ge17A-(2q+p(16-y))e+12ph$.
For the upper bound write $F(s,a)$ for the number of forced members
in $U$ containing an edge of the class. It is $L_{17}(a)$ plus 13
in case $(5,3)$, and $L_{17}(a)$ otherwise. Put $R'(s,a)=R_s$
except that $R'(4,3)=0$, since the lone exception contains $z$.
Write $g_i$ for the successive marked pair counts. We need
$$
 I\le26+\min\left\{
  \sum R'(s,a),\
  \sum(C_s-F(s,a))-2\binom{17}3-\sum_{i<j<k}g_i g_j g_k
 \right\}.
$$
The first entry counts possible suppliers of independent sets. For
the second, charge those sets and every membership needed through
$z$. Forced members in $U$ contribute nothing. Selecting one marked
pair in each of three different classes gives a four-set through
$z$ charged at least three times although it needs only two.
These sets are distinct because every marked pair belongs to just
one class.

## The last profile

[neighborhood_price.py](neighborhood_price.py) validates every price
by enumerating integer partitions for the triple bounds. It tests
all multisets of twelve class records with $\sum g_i\le17$ and
$\sum C_s\ge\binom{18}4+\binom{17}3-26$. These two tests leave
1,688,255 profiles. The lower and upper bounds on $I$ are compatible
only for

| $(s,a)$ | $(0,0)$ | $(4,4)$ | $(4,3)$ | $(4,0)$ |
|---|---|---|---|---|
| Count | 2 | 5 | 3 | 2 |

Here $I\le351$. For a class of type $(4,3)$ let $u$ be its center
and $L$ its three unmarked leaves. Its only exception $L\cup\{z\}$
cannot be in two other classes since then we could replace the class
by its star. Consequently all edges induced by $L$ must be supplied
by at most one other class. No class in this profile has a triangle
of pairs, so $G[L]$ has at most two edges.

For the edge $u\to v$ with $v\in L$ use $t=3-d_{G[L]}(v)$.
At least this many neighbors of $u$ in $L$ are not common neighbors.
The three values sum to at least five, gaining at least two over the
initial bill parameter sum of three. Over the three classes the gain
is at least six. In the last price row this raises the lower bound
to **361**, a contradiction. Run `leancap-run python3 -B neighborhood_price.py`
to check the arithmetic.

## Smaller traces

In the constrained leading-coefficient problem, the smaller-trace
conditions disappear with no marks. Erasing the sole mark also
leaves none. A one-exception class cannot accept a smaller trace
missing its center since that trace has more than one four-extension
away from the center. Thus all star replacements made with the mark
still present preserve the required acceptances. Together with
[star stripping](radius-core.md#proof-and-finite-bounds), this proves
the order reduction for that problem too.

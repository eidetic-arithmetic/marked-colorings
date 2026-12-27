# A single empty core forces just two larger cores

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Suppose $7+W$ intersecting five-families on sixteen points supply
$1+e(S)$ at every five-set for arbitrary nonnegative integer weights
of sum $W$. Let $X$ be a deficient four-set, so $e(X)$ classes
are absent from $Y=V\setminus X$. Among the nonempty restrictions
to $Y$, let $z$ count those with empty core, $M$ be the multiset
of cores of size at least two, and $s_y$ count singleton cores at
$y$. Put $m=|M|$.

If $z=1$ then **$m=2$**. The possible sizes are $35,44,45,55$,
writing one digit per core. The family yielding the empty core
has no transversal pair and at most **606** members, at most
**444** for $44$. If the two cores both have size four, they are
disjoint. No maximality assumption is needed.

The [surplus-color argument](Lower-Surplus.md#theorem) completes
this reduction by excluding the remaining two-core cases.

## How many singleton colors can be missing?

For arbitrary $z$ put
$$
    a_y=1+e_y-s_y,\qquad h(S)=a(S)-\#\{K\in M:K\subseteq S\}.
$$
Thus $a(Y)=m+5+z$. By the [extension count](Lower-Deficient.md#a-covering-condition-on-the-cores),
$a_y\le q_y$, the number of cores of $M$ containing $y$.
For a five-set $S\subseteq Y$, the empty-core families must supply
at least $h(S)-4$ colors. Hence
$$
       h(Y)=5+z,\qquad h(S)\le |S|+z-1\quad (|S|\le5).      \tag{1}
$$
To see the second assertion for smaller sizes, $h$ is submodular.
The marginal contribution of a new point decreases as the set
grows, since it completes weakly more cores. Whenever $h(S)<h(Y)$,
some point increases it by at least one. If $h(S)\ge h(Y)$, some
one-point extension still has value at least $h(Y)$, since the
marginal contributions sum to at least $h(Y)-h(S)$. Descending
from size five now proves (1). In particular $s_y\ge1+e_y-z$.

Suppose henceforth $z=1$. Each $a_y\le1$, so
$$
          P=\{y:a_y=1\}\subseteq\bigcup_{K\in M} K,\qquad
          |P|\ge m+6 .
$$
Every five-set in $P$ containing no whole core of $M$ must appear
in the unique empty-core family $R$ and in every singleton family
at each of its points. This follows by equality in the five-set
count. In particular two such five-sets cannot be disjoint.

## Four or more larger cores give disjoint compulsory sites

Write $b$ for the number of cores of size at least three and $p$
for the number of pairs. If $m\ge4$, [the four-list bound](Lower-Four-Lists.md#theorem)
gives $b\le2$ and the pair graph has matching number at most $3-b$.
It therefore has at most $p+3-b$ nonisolated vertices, since each
nontrivial component contributes at most one more vertex than edge.

If $b=0$ the union is too small. If $b=1$ then the bound
$p+2+5=m+6$ on the union is attained. Thus $P$ is the union and
the pair graph has two components, both trees of matching number
one, hence stars, separate from the five-block. There are $p\le5$
leaves since $m+6\le12$. Take the two centers and three points of
the five-block on one side. Take the remaining two points of that
block and three leaves on the other. Both sites are compulsory.

If $b=2$ the pair graph is a star or a triangle, allowing repetitions.
The two larger cores together cover at least seven points of $P$
outside this graph since $|P|\ge p+8$. Each covers at least two
there. Choose disjoint pairs there, one in each larger core. We
will take one point of each pair on each side and split any
surviving graph edges between the sides. For a triangle first omit
one vertex, if all three are present. This leaves at least ten points
since $p\ge3$. In the star case retain at most three leaves if the
center is present, omitting at most $p-3$ when $p\ge3$. Again at
least ten points remain. The graph edges left require at most three
places per side. Fill the two sides to size five arbitrarily from the
remaining points. These are disjoint compulsory sites as claimed.

## Three larger cores give a matching

Take any nine-set $U\subseteq P$. The three traces $K\cap U$ cover
$U$. Choose disjoint pairs in all traces of size at least two.
Indeed any two traces cover at least four points since the third
has size at most five. Hall's theorem gives two representatives
per trace of size at least two. If a trace has size one, omit its
point from the pairs. The other two traces then cover at least eight
points outside it and each covers at least three. There is at most
one such singleton trace.

Complete to four pairs on eight points of $U$, still omitting the
point of a singleton trace if present. Let $A$ take exactly one
point per pair. Then $U\setminus A$ is a compulsory five-set.
For every $v\in Y\setminus U$, $A+v$ contains no whole core
of $M$. For a trace with a pair this is clear, for a singleton
its point was omitted, and a core disjoint from $U$ requires at
least two outside points. Also $A+v$ cannot use $R$, by the
opposite compulsory site.

Since $m=3$, actually $|P|=9$ and $a_v=0$ off $U$ once this
matching works, as follows. If $|P|\ge10$ and $v\in P\setminus U$,
$A+v$ itself would be compulsory. Hence $U=P$ and $a(Y)=9$
gives the assertion about $a_v$. Now every $A+v$ must use all
$1+e_v$ singleton families at $v$.

Pair the four points of $X$ as well. For any five-set $S$ taking
at most one point in each of these six pairs, $S\cap U$ extends
to some $A$ as above. Hence $R$ cannot serve $S$. A singleton
family at $y\in U\setminus S$ cannot serve it either, by choosing
$A$ avoiding $y$ so that $U\setminus A$ uses $y$. For a singleton
family at $v\in Y\setminus U$, instead take the transversal opposite
to $A$ and add $v$. This required member misses $S$. Consequently
only $e(S\cap U)$ singleton colors are available. Just $3+e(X)$
families remain to supply $1+e(S\cap X)$ on this matching, contrary
to [ten losses](ten-losses.md#theorem). This extends the
[disjoint-block argument](Lower-Three-Blocks.md#twelve-retained-points)
to overlapping cores.

## Two larger cores

A single core cannot cover $m+6$ points. For $m=2$ take any eight
points of $P$. Assign each point to one of the two cores containing
it. This partitions the eight into blocks of sizes $35$ or $44$,
since neither size exceeds five. Any five-set there avoiding both
whole blocks avoids both cores. Thus [the sharp two-block
bounds](Lower-Blocks.md#theorem) apply. The union has size at
least eight, which gives the list in the theorem and disjointness
when the sizes sum to eight.

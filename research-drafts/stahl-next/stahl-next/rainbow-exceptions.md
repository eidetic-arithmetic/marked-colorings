# Ordering the exceptions outside a rainbow pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

If there is a saving on five-sets with weights supported on at
most five points, its **least order** is at most **27**. This
uses no upper bound on the weights. In particular, in the
[rank-five first-failure tests](five.md#theorems), at 28 through 31
one need only consider at least six positive points. The later
[four-group argument](rainbow-greedy.md#result) excludes 27 as well.

## A general ordering argument

Here is the part independent of the palette construction. Work
in rank $k$ with additive point weights, on a ground containing
two disjoint ordinary $(k-1)$-sets $X,B$ and a further ordinary
set $R$. Suppose distinct colors $c_v$ for $v\in R$ serve both
$X+v$ and $B+v$. Assume the following.

* On every $k$-set in $R$ at least one of these colors serves.
* No nonempty $D\subseteq R$ can be deleted together with its
  colors $c_v$, $v\in D$, leaving the demands met off $D$.

Then
$$
                            |R|\le(k-1)^2 .
$$
In fact there is an ordering of $R$ and a choice of a member
$E_v$ of each $c_v$ missing $v$, with every point of $E_v\cap R$
earlier than $v$. Given the points already chosen, take $D$
to be all remaining points of $R$. Some $c_v$ with $v\in D$
has a member avoiding $D$, since otherwise that deletion works.
Use this $v$ next with such a member $E_v$.

Each $E_v$ meets both $X$ and $B$ by intersection in $c_v$.
Draw an edge from $v$ to each point of $E_v\cap R$. This gives
at most $k-2$ earlier neighbors per point. A $k$-set in $R$
served by $c_v$ contains $v$, by intersection with $X+v$,
and contains a point of $E_v$. Thus there is no independent
$k$-set. Greedy coloring in the chosen order uses at most
$k-1$ colors, each at most $k-1$ times.

The edges need only witness necessary intersections for the
actual members on $R$. We never assume they are transversal
pairs on the original ground.

## The two four-sets

Take any least-order saving with support at most five. Write $T$
for five designated points containing that support, $n=m+5$
and $p=m-8$. Smaller orders through thirteen are
[already settled](five.md#single-demand-certificates). There
are $n-9+W=p+4+W$ names, padding if necessary. Fix a trimming
to exactly the demands. Apply the
[five-mark theorem](five-squares.md#theorem). We obtain disjoint
ordinary four-sets $X,B$ and the following partition of the names.

* $L$ is the $W+1$ names on $T$.
* Each of three further names in $C$ occurs on a site inside
  $T\cup X$ with at least two ordinary points, and also on
  such a site inside $T\cup B$.
* The remaining $p$ names are distinct $c_v$ with $v$ ranging
  over the ordinary points $R$ off $X\cup B$. Each $c_v$ occurs
  at $X+v$ and $B+v$.

Return to the full palettes, even after maximal enlargement.
On any site inside $T\cup X\cup R$ a name $c_v$ requires $v$,
by disjointness from $B+v$ otherwise. The same holds with $X,B$
exchanged. On ordinary sites inside $X\cup R$ or $B\cup R$
**only** these indexed names can occur. Indeed $L$ is forbidden
by $T$ and $C$ by its occurrences on the opposite side. In
particular the two full palettes at $X+v,B+v$ are both the
singleton $\{c_v\}$.

The ordering lemma now applies. A deletion as there would
preserve the weights and remove exactly as many names as points.
It would give a smaller saving with at least thirteen points.
Consequently $p\le16$, proving $n\le29$.

## Independent points and the equality case

For the graph in the ordering argument every independent
$I\subseteq R$ satisfies
$$
 \left|\bigcup_{v\in I}(E_v\cap X)\right|\ge |I|,\qquad
 \left|\bigcup_{v\in I}(E_v\cap B)\right|\ge |I|.                \tag{1}
$$
Otherwise complete $I$ to a five-set using $X$ or $B$ while
avoiding the indicated union. Only $c_v$ for $v\in I$ are
possible, and the site misses all their witnesses.

Write $P=L\cup C$, so $|P|=W+4$. Let $Y$ be one side of
the rainbow pair and $Z$ the other. For a nonempty $J\subseteq T$
suppose a twelve-point set $G\subseteq Y\cup R\cup(T\setminus J)$
contains all of $T\setminus J$. Pair its points. If for every
$v\in G\cap R$ a member of $c_v$ missing $v$ meets $G$ only
possibly in the mate of $v$, we have a contradiction.

Indeed every site on $G$ using at most one endpoint per pair
can use only $P$. Indices outside $G$ are excluded by the
opposite side, and a site containing $v$ misses the specified
member of $c_v$. On the other hand, extend $J$ to a five-set
by points of $Z$. This site also uses only $P$, and takes at
least $1+e(J)$ of its names away from the whole paired ground.
The remaining $W-e(J)+3$ names are one short of the
[matching price](matching-cube.md#theorem). The witnesses for
this test may be chosen anew for each pairing.

In particular let $I$ be an independent four-set. It cannot
happen that the $E_v$, $v\in I$, each meet $Y$ just once and
between them meet at most one mark. Otherwise let $J$ be a
single mark containing this trace. Pair each $v$ with its
point in $Y$, a bijection by (1), and pair the four remaining
marks arbitrarily. This gives precisely the forbidden test
on $I\cup Y\cup(T\setminus J)$.

Now repeatedly choose the latest remaining vertex and remove
it together with its remaining neighbors. At $p\ge13$ this
selects exactly four independent vertices $I$ since each step
removes at most four vertices. Its witnesses have
$$
 \sum_{v\in I}\bigl(|E_v\cap X|-1+|E_v\cap B|-1+|E_v\cap T|\bigr)
 =12-\sum_{v\in I}|E_v\cap R|\le16-p.                         \tag{2}
$$
Indeed each of the $p-4$ discarded neighbors is counted at
least once. With at most one extra point, one of the two sides
passes the forbidden test. This proves $p\le14$, hence $n\le27$.

At $p=14$ equality holds in (2). The four outside traces
$E_v\cap R$ partition $R\setminus I$. Either two distinct marks
occur and both sides have singleton traces throughout, or no
mark occurs and each side has one extra point. In the latter
case the two extra points may be in the same witness.

## Restrictions on individual colors

In the same setting a star of transversal pairs centered at
an ordinary point with four or more marked leaves **must be
in $L$**. It cannot belong to $C$, since a member missing its
center must contain all the leaves, leaving at most one
ordinary point. If it is $c_v$, the center is $v$, since
otherwise one of the two ordinary sites misses the center.
A member missing $v$ must meet both $X$ and $B$, again
impossible. In particular an ordinary Hilton–Milner exception
cannot have exactly four marks, as such a class would miss $T$.
And whenever a class with at least four marked leaves occurs
at an ordinary center, $T$ is tight. The choice of the trimming
at $T$ was arbitrary.

A star of at least two pairs centered at a mark, or a triangle
with a marked vertex, cannot be $c_v$. In the star case both
ordinary sites would have to contain the two leaves. In the
triangle case both would have to contain the same two ordinary
vertices. Thus at most three colors of these forms can have
an ordinary member, since such a member forbids $L$.

At most four indexed classes can have no member on $R$,
by applying the covering condition to any five such indices.
This includes all indexed stars at ordinary centers with
three marked leaves. Their centers have to be their indices,
and each $E_v$ uses up its two remaining positions in $X,B$.
Consequently of the following colors there are **at most
seven in total**.

* Stars at a marked center with at least two leaves and an
  actual ordinary member.
* Triangles with exactly one marked vertex.
* Stars at ordinary centers with three marked leaves and at
  least one ordinary leaf.

All miss $T$ by disjointness from an ordinary member or by
an ordinary transversal pair. Hence they use only the three
names in $C$ or the four indicated indexed classes. The last argument only needs
that the indexed classes counted have no member on $R$.

## Ten ordinary Hilton–Milner exceptions

For $n\ge15$ in the same least-order problem, assume the classes
are maximal. There are **at most ten** Hilton–Milner classes at
ordinary centers with an exception containing at least one
ordinary point. Of them **at most nine** have exceptions entirely
ordinary. We give the argument since the two ordinary four-sets
control the number of these classes independently of $n$ and $W$.

We use [ordinary simplicity and the triangle argument](thirtyfour.md#which-colors-can-close-a-triangle)
and [the palette inclusions at an ordinary center](thirtyfive.md#four-distinct-intersecting-exceptions).
The needed deletions retain the support bound and do not need
minimality in the weights. In particular the exceptions here
are distinct, and for two meeting exceptions neither center
lies in the other exception.

Let $H$ be the indices $v$ at which $c_v$ is Hilton–Milner
centered at $v$, and put $h=|H|$. Its exception $E_v$ meets
both sides. The ordinary graph on $H$ with edges $vw$ for
$w\in E_v$ is triangle-free. A triangle of three colors is
impossible by deletion. A wedge at one center closed by another
Hilton–Milner class would put the closing center in an exception
meeting its own. This graph uses precisely the chosen edges
within $H$ from the ordering argument, since the exceptions
are unique.

Every other class in the count gives at least two ordinary
transversal pairs between $X$ and $B$.

* A class in $L$ would have exception $T$ and is outside the
  count. For a class in $C$ its center belongs to one of the
  two sides, since it must serve two distinct sites there.
  Its exception is on the opposite side with at least two
  ordinary points. It must contain a mark too, in order to
  serve a site on the center's side through that center.
* For an indexed class centered elsewhere the center belongs
  to $X$ or $B$, and the exception is the opposite four-set
  with the index. This gives **four** such pairs.

Let $e$ count all these pairs. For $x\in X$ let $H_x$ consist
of $v\in H$ with $x\in E_v$. This is an independent set, since
its exceptions meet. No $E_v$ with $v\in H_x$ contains an
opposite endpoint $y\in B$ paired with $x$ among the $e$ pairs.
Otherwise it meets the exception of the class giving this pair
and contains its center. By (1),
$$
                  |H_x|\le4-\deg_e(x),\qquad
        \sum_{v\in H}|E_v\cap X|\le16-e.
$$
Two exceptions with the same singleton trace on $X$ would
meet, so (1) excludes them. Thus $2h-4\le16-e$ and
$h+e/2\le10$, proving the first bound.

In fact $h=10$ is impossible. Equality would give all four
singleton traces and six two-point traces on $X$. The latter
are distinct since a repeated trace and one of its singleton
traces would give an independent triple violating (1).
For each two-point trace, its two singleton indices must be
adjacent. Otherwise all three indices would be independent.
This gives a clique on four indices, contradicting triangle
freeness. Now $h\le9$ and the entirely ordinary count is at
most $h+e/4\le(10+h)/2<10$.

# Two marked points at every order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $n\ge10$. Give the five-sets demand $1+e(S)$ with nonnegative
integer weights on at most two points. Then the price is exactly
$$
                           n-8+\sum_i e_i .
$$
In particular a first failure of the last Stahl residue at rank
five needs **at least three distinct marked points** after the
star reduction.

Ordinary coloring and full stars give the upper bound. The lower
bound follows by complementary sets at ten, by the incidence count
at eleven, by [winding](winding.md#marked-consequence) at twelve
and by the [three-mark result](three-thirteen.md#theorem) at thirteen.
At eleven, $462+210\sum e_i$ incidences are needed and each name
provides at most 210.

Suppose there is a saving at $n\ge14$. Designate two marked
points $x,y$ with weights $w_x,w_y$ and use the
[ordinary-pair theorem](ordinary-pairs.md#theorem). Put $m=n-2$,
$p=m-8$ and $d=m-4$. Choose one name per ordinary set and retain the full palettes
on every marked set. Some $d$
ordinary points $D$ see $p$ names $C$, which suffice for every
ordinary set using at most one of the four other ordinary points
$H$. Every $D$ with one further point $v$ sees at most $p+e_v$
names. This bound holds on any $d+1$ points with their total
weight in place of $e_v$, by the demand on their complement.
A set is exceptional if none of its names is in $C$. Every cyclic
order needs two disjoint stable exceptions and at least one of
these two must be ordinary.

## Four pairs with a unique common point

For a pair $P$ of $H$ let $G_P$ consist of the triples of $D$
giving ordinary exceptions with $P$. By the ordinary-pair theorem
every nonempty $G_P$ has a common point. Call $P$ tight if there
is just one such point $v_P$.

**Four tight pairs form a cycle on $H$.** Label each pair by
any common point, freely if empty. If all pairs are tight we
are done. Otherwise choose two opposite pairs with different
labels, using a pair with a choice of at least two labels.
By the [two cyclic prescriptions](five-outside.md#labeling-the-ten-pairs)
the remaining four pairs have equal labels on opposite pairs.
Indeed those prescriptions on four points block all ordinary
stable exceptions, which is impossible here as well. Since the
remaining four labels could be chosen independently, each has
only one choice. They form the required cycle.

Fix such a cycle. For each of its edges $P$ make an assignment
as in the [single exemption argument](adjacent-pairs.md#a-single-exempt-point).
For every $i\in D-v_P$ choose a name of $C$ missing on
$(D-i)\cup P$. This is possible since this ground sees an
exception. On $D\cup P$ each assigned name requires its full
block. Either

* one name repeats, with a block of size five, and one name is
  free, or
* two names repeat, with disjoint blocks each of size at least
  three and together of size at least eight.

Indeed the point $v_P$ is counted with the two blocks for the
[weighted cube bound](weighted-cube.md#theorem), giving total
at least nine. This is precisely the count with an exemption in
the cited argument.

## Neighboring assignments

Consider two consecutive cycle edges $P=ab,Q=ac$.

**If both have two repeats, their lists differ.** Otherwise on
$D\cup\{a,b,c\}$ prescribe $v_Q,a,b,c$ in order, leaving only
$Q$ as a possible outside pair and blocking its exceptions.
Prescribe an edge inside each block from both assignments. For
$P$ take the two disjoint edges avoiding $v_Q$. For $Q$ the
blocks already avoid $v_Q$ and have size at least three, so
the [linear forest lemma](five.md#a-general-cycle-lemma) applies
with at most three preceding ordinary edges. Both names disappear,
leaving $p-2$ where Schrijver requires $p-1$.

**The two kinds of assignments cannot be neighbors.** Suppose
$P$ has two repeats and $Q$ has one, with block $B$ of size five,
name $b_0$, exempt point $v=v_Q$, and free name $u$.
Every four points of $B+v$ with $a$ have name $u$, so $u$ has
no common point in $D$ on $D+a$. Thus it is neither repeat at $P$.

If $b_0$ repeats at $P$, its block there lies in $B$ because the
name occurs on $D$. The other repeat is a singleton at $Q$, say
at $w$. Prescribe the path $v,a,b,c,w$. The common name is
suppressed by an edge of its $P$ block, disjoint from $v,w$.
For the other name choose an edge of its $P$ block using at most
one of $v,w$, possible since the block has size at least three.
The edge $cw$ excludes this name on sets outside $D\cup P$.
As before the two names and all exceptions disappear.

Otherwise both repeats at $P$ are singleton names at $Q$, say
at $w_1,w_2$. Choose two points of $B+v$ which together with
$w_1,w_2$ contain neither block at $P$. Indeed each block has
at least three points, so we can omit one point of each outside
$\{w_1,w_2\}$. Take these four points with $a$. Neither singleton
name can be used, and the only option at $Q$ is $u$. The four
remaining points of $B+v$ with $c$ also need $u$, a contradiction.

## Pooling the four ordinary points

Suppose all four edges have two repeats. By the preceding section,
at each $h\in H$ at least three different names repeat in the two
incident assignments. Prescribe a linear forest in $D$ meeting
all eight blocks in edges.

To check the forest assertion, shrink each pair of blocks to sizes
$3,5$ or $4,4$. With $t$ pairs of the first kind, process $t$
triples, $8-2t$ quadruples and $t$ five-sets. In the
[forest schedule](five.md#a-general-cycle-lemma) only the
quadruples can need reservations. For $t=0$ the last two require
one and two, available from the first four steps. For $t=1$
only the last requires one, available from the first step.
No reservations are needed for $2\le t\le4$.

Thus in $D+h$ the admissible sets, those containing no prescribed
edge, lose at least three names of $C$. As $|C|=d-8+4$, the
[pooling theorem](optimal-traces.md#theorem) with $k=5$ forbids
adding any further point whose extensions of four-sets in $D$
all have a name in $C$. But $x$ is just such a point.
This excludes two repeats throughout the cycle.

## One repeat on every edge

For each edge $P$ let $B_P$ be the block of size five and $u_P$
the free name. All four assignments have **the same block $B$
and free name $u$**.

Indeed at $P=ab$ and $Q=ac$ the free name on $D+a$ has no
common point in $D$ as above, so is free on both sides.
Every triple of $B_P$ with $P$ has this name, since it avoids
$v_P$. Every four points of $B_Q+v_Q$ with $c$ do too. If
$B_P$ were not contained in $B_Q+v_Q$, we could take disjoint
such sets, since the two inside grounds have union of size at
least seven. Thus $B_P\subseteq B_Q+v_Q$. If $B_P\ne B_Q$ it
would have name $u$ by the assignment at $Q$, although it has
the repeated name at $P$. This proves agreement along the cycle.

Let $P'$ be the opposite cycle edge to $P$. For any pair $T$
in $B$ and any $w\in D\setminus B$, the site $w+T+P$ cannot
use $u$ since $(B\setminus T)+P'$ has that name. It follows that

* for $w\ne v_P$ the site has the singleton name at $w$, since
  it is not exceptional,
* for $w=v_P$ it is exceptional.

For any pair $I$ of $B$, the $d$ points $(D\setminus I)\cup P$
therefore see all $d-6$ singleton names, $u$ on
$(B\setminus I)+P$ and an exceptional name. This already gives
$p$ names. They include all of $C$ except the name of $B$.

There is just one exceptional name $E$ on all the indicated
grounds for all four cycle edges. For a fixed $P$, the names of
$v_P+T+P$ agree for intersecting pairs $T$, since they avoid a
common pair $I$ of $B$. Use connectivity. For an adjacent cycle
edge $Q$, add the third outside point to the displayed ground.
This does not increase the number of names, and now shows one
of the exceptions at $Q$ as well.

Finally, prescribe the two edges of $H$ outside our four-cycle.
Every stable set uses at most two points of $H$, and if two,
they are a cycle edge. Take disjoint stable exceptions. Their
union misses at least one mark. Each must use at least one
point of $H$, since $D$ with either mark contains no exception.

An ordinary exception must have name $E$. Indeed extend its
outside part to a cycle edge $P$ and take $I$ in $B$ avoiding
its at most three inside points. For an exception with one mark
$z$ do the same and add $z$ to the displayed ground. This permits
at most $w_z$ additional names. There are at most $1+w_z$ names
outside $C$ there, one of them $E$. The exceptional set must
receive **all $1+w_z$ of its required names** outside $C$.
It therefore uses $E$ as well. The disjoint exceptions share a name, a contradiction.

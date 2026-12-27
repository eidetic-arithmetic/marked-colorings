# A pair with no common point in its extensions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [one-mark local problem](six-outside.md#theorem), suppose $m\ge13$,
every $m-4$ points see at most $p=m-9$ names, and $D$ of size
$d=m-5$ sees all $p=d-4$ names of a set $C$. Write $H=U\setminus D$.
An exception has a name outside $C$ and uses at least two points
of $H$. For a pair $P\subset H$, put
$$
 G_P=\{T\in\tbinom D3:T\cup P\text{ is exceptional}\}.
$$
**Some $G_P$ is nonempty with empty intersection.**

Thus one can make a single assignment using $P$ on **all** of $D$,
with exactly two repeated names and just eight through ten points
in their two blocks. This conclusion requires no upper bound on the
total palette.

## Moving a point to the outside

First we strengthen the [six-point argument](six-outside.md#theorem).
Let $D_0$ have $m-6$ points, and write $H_0$ for the remaining six.
Suppose all sets using at most two points of $H_0$ have names in
$C$, and $D_0+v$ sees all $p$ names of $C$ for some $v\in H_0$.
We show that this too is impossible.

Use the [triple prescription](six-outside.md#forcing-a-triple) with
$D_0,H_0$. It only needs the condition on sets with at most two
outside points. Make the assignments **only on triples containing
$v$**. Every name in $C$ occurs on each of these triple grounds,
so every block still has size at most five. The
[one or two repeated names](six-outside.md#one-or-two-repeated-names)
argument still applies, as does the [comparison of two assignments](six-outside.md#comparing-two-assignments).
For every pair $va$, all four triples through that pair were used,
so [at least one has just one repeated name](six-outside.md#every-pair-belongs-to-a-triple-with-just-one-repeated-name).

On the five points other than $v$, draw $ab$ if $vab$ has one
repeated name. There are no isolated vertices. In each connected
component the free name $u$, block $B$ of size five and its name
$b$ are constant. To justify the assertion about $b$ when the
full palette first appears on $D_0+v$, its occurrence there has to
contain all five points of $B$ and is therefore $B$ itself.

If a vertex $a$ has both a neighbor and a nonneighbor, the
[propagation argument](six-outside.md#propagation-on-the-six-points)
at $P=va$ forces every edge of its component to contain $a$.
Any neighbor then has degree one, so the same argument there
forces the component to be a single edge. If the graph is not
complete, each component contains a vertex of degree below four
and would be a single edge. This cannot cover five vertices.
Thus all ten triples have one repeated name, with the same $u,B,b$.

Every pair of $H_0$ now belongs to one of the ten triples. As
in the [final contradiction](six-outside.md#the-final-contradiction),
for each pair $T$ of $B$ and four-set $Y$ of $H_0$, the ground
$(D_0\setminus T)\cup Y$ sees at least $p-1$ names in $C$.
Every pair in $B$ with a triple containing $v$ has a name outside
$C$. Take a triple $X$ avoiding $v$ and an exception $X+Q$ with
$Q$ a pair of $D_0$, available by the triple prescription.
Take $T\subseteq B\setminus Q$ of size two, and $Y=X+v$.
Any pair in $B\setminus T$ with a triple in $Y$ containing $v$
is an exception in this same window, hence has the name of $X+Q$.
Take in particular the pair $T$ itself with the complementary
triple $H_0\setminus X$. It has this same name, by the connectivity
argument for pairs of $B$ and triples through $v$: intersecting
pairs avoid a common pair of $B$, and the triples through $v$ are
connected by single exchanges. This gives disjoint equal names.

In the five-point situation, if every triple of every $G_P$ contains
$v\in D$, apply this result with $D_0=D-v$ and $H_0=H+v$.
Indeed all exceptions then use at least three points of $H_0$.
This also rules out all $G_P$ empty.

## Labeling the ten pairs

Suppose the result fails. Label each pair $ij$ of $H$ by a point
$w_{ij}$ common to every triple in $G_{ij}$, freely if empty.
We show that any such labeling is constant.

Choose four points $a,b,c,d$ of $H$. In any cyclic order with one
extra point there must be two disjoint stable exceptions by
[merging names](six-outside.md#forcing-a-triple). In particular some
stable exception must avoid the fifth outside point. We will block
all such exceptions in two ways.

1. **If $w_{ac}\ne w_{bd}$, all four edges joining the two pairs
   have labels different from both.** Indeed make the path
   $w_{ac},a,b,c,d,w_{bd}$. Any stable exception avoiding the fifth
   point must use one of $ac,ad,bd$ as its exact outside pair.
   The first and last are blocked by the end edges. If $ad$ has
   either of those labels it is blocked too. Permuting the ends
   of the two pairs proves the assertion.
2. **In that situation opposite joining edges have equal labels.**
   Suppose $w_{cb}\ne w_{da}$ as well. By the first rule the
   four labels of $ac,cb,bd,da$ are all distinct. Prescribe
   $ab,cd$ and join $a,c,b,d$ to these four labels respectively.
   This is a linear forest. A stable exception avoiding the fifth
   point needs one of the four joining edges between $ab$ and $cd$,
   and each such choice is blocked. Relabeling gives both equalities.

If two disjoint pairs have different labels, take them to be
$12,34$. Then $w_{13}=w_{24}$ and $w_{14}=w_{23}$, both different
from the first two labels. Now $w_{15}\ne w_{13}$ by the first
rule on $15,34$ if the contrary equality holds. Thus $15,24$ have
different labels and $w_{25}=w_{14}=w_{23}$. This violates the
first rule for $25,34$. All disjoint pairs have equal labels, so
all pairs do by connectivity.

Since empty pairs could be labeled freely and there are at least
two points in $D$, there are no empty pairs. The common label lies
in every exceptional triple, contradicting the preceding section.

## Two repeated names at a pair

Take $P$ as in the result. For each $i\in D$, the $m-4$ points
$(D-i)\cup P$ see a name outside $C$. Assign a missing name of
$C$ to $i$. In $D\cup P$ every occurrence of an assigned name
contains its entire block, of size at most five by occurrence in $D$.

Let $t$ names repeat and let $s$ points lie in their blocks.
There are $s-4-t$ free names. On $D\cup P$ prescribe $P$ and
one pair in each repeated block. All stable sets have names in $C$.
Schrijver requires $d+2-8=p-2$ names, giving $t\le2$. With $t=1$
there would be a single block of size five and no free name.
Four of its points with one from $P$ have no possible name.
With $t=2$ and no free name the blocks total six. Take four points
omitting one in each, then one point of $P$, again impossible.
Thus $t=2$ and $7\le s\le10$.

If $w$ has a singleton name $c$ in this assignment, the only
common point of its members on $D+a$, for each $a\in P$, is $w$.
Indeed if they also require $z\in D-w$, prescribe the path
$z,w,a',a$ with $a'$ the other point of $P$, together with one
pair from each repeated block. These form a linear forest since
$w$ lies outside the two blocks. The stable sets on $D\cup P$
would lose a third name. The point $a$ itself is never common
since $c$ occurs on $D$.

## Removing the singleton points together

**The two blocks total at least eight.** The only remaining size pairs
are $(3,5),(4,4),(4,5),(5,5)$.

Write $A,B$ for the two blocks, $V=A\cup B$, $W=D\setminus V$,
and $F=V\cup P$. Suppose $|V|=7$. There is just one free name $u$.
Choose four disjoint pairs in $F$, including $P$, a pair in $A$
and a pair in $B$. A fourth pair fits since $|F|=9$. Complete to a
perfect matching on the **twelve points** $V\cup H$.

Let $T$ take one endpoint from each of the first four pairs.
The five-set $F\setminus T$ contains neither of the blocks, no
point of $W$ and only one point of $H$. It must have name $u$.
For every $w\in W$, the set $T+w$ likewise contains neither block
and only one point of $H$. Its options are $u$ and the name
assigned to $w$. Disjointness rules out $u$.

Consequently every subset $S$ of $V\cup H$ taking at most one
endpoint per pair admits **the same witness for all the singleton
names**. Choose $T$ as above disjoint from $S$.

* If $|S|=5$, its name differs from every singleton name by
  comparison with $T+w$ for all $w$.
* If $|S|=4$, the $m-4$ points $U\setminus S$ see all $|W|$
  singleton names. They see at most $p-|W|=3$ further names.

Thus on the twelve points, among the five-sets taking at most one
endpoint per pair, those avoiding any such four-set see at most three
names. This contradicts the [incident-square theorem](square-cube.md#the-price-with-one-marked-point).
Indeed the opposite choices to the four-set specify a square,
and every edge incident to that square gives one of these five-sets.

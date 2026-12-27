# Saving two names against four marked points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On the five-sets of $n\ge10$ points prescribe demand $1+e(S)$,
where the nonnegative integral weights have sum $W$ and are supported
on at most four points. **Any $n-10+W$ intersecting families miss at
least six individual payments.** The missing payments may coincide.
At $n\le13$ the conclusion holds for arbitrary support.

We will use the dimension count from [signed faces](rainbow-pairs.md#images-of-the-dual-cells)
twice. Locally we can afford the loss of any five complementary
comparisons out of six. Globally the number of symbols can equal
the number of ordinary points. In that case we count which facets
a signed singleton can reach.

## Growth with an extra name missing

Color the five-sets of $N\ge10$ points, omitting at most five sites.
Use one name per remaining site and different names on disjoint sites.
Write $r$ for the number used and $r_v$ for the number used off $v$.
Suppose
$$
                   b=\sum_v(r_v-(N-7))_+\le5 .
$$
Then $r\le N-5$, and if $b\le2$ then $r\le N-6$.

Indeed put $r=N-7+t$, $t\ge2$. A color's core is the intersection
of its sites. Deleting $v$ loses precisely the colors whose cores
contain $v$. As in [sparse growth](sparse-growth.md#theorem), if
$H$ cores have size at least three, then
$$
       3H\ \ge\ \sum_c |I_c|-2r
          \ \ge\ (t-2)N+14-2t-b .                         \tag{1}
$$
We can suppress colors on a cycle by putting an edge in each of
their cores. Any linear forest of at most five edges suffices
for this step, since we can [hit the five omissions as well](five-edges.md#theorem).
Schrijver requires $N-8$ remaining colors. Thus suppressing $t+2$
colors is impossible.

For $t=2$ take $b\le2$, so $H\ge3$. Use four triples in the
cores if available. If $H=3$ there must be another core with a
pair, since otherwise the core sum is at most $15+N-8<2N-2$.
Use this pair and three triples. Both schedules make a linear
forest by [the cut rule](five.md#a-general-cycle-lemma).
For $t=3$ we have $H\ge5$, and five triples suffice. At the
first step reserve the cut of the last triple, so at most three
earlier edges cross it.

For $t\ge4$ and $N\ge11$, (1) gives $H\ge t+3$. Delete a
point losing $l\ge t$ colors, possible by the core sum. Of the
surviving cores at least $t+3-l$ still have size at least three
if this number is positive. Suppress that many with at most
three edges, and suppress the remaining omissions. At most
$N-10$ colors remain instead of the required $N-9$.

At $N=10$, $r\ge7$ in this last case. The core sum gives
$\sum_c(5-|I_c|)\le35-5r$, forcing $r=7$ with every color
used just once. This does not cover even 247 sites.
This proves the growth assertion.

## Opposite comparisons

Suppose there are at most five missing payments. For $n\ge14$
designate four points containing the support, allowing zeros.
Write $U$ for the other $m=n-4$ points and $p=m-8$. We have
$p+2+W$ names. Trim to at most demand at each site. At ordinary
sites keep the one name if present. Let $P(A)$ be the ordinary
names used off $A\subseteq U$ and $O=P(\varnothing)$.

Write $\lambda_v$ for the loss at the site of all four marks
and $v$. That palette is disjoint from $P(v)$, so
$$
                   |P(v)|\le p+1+\lambda_v .
$$
Since $p+1=m-7$, growth gives $|O|\le m-5$, improving to
$m-6$ if $\sum\lambda_v\le2$.

Consider a signed face $(A,B)$ on $U$, that is, two disjoint
subsets with nonempty union. Suppose $P(A)=P(B)=D$. A site
using ordinary points only in $A$ avoids all names of $D$, and
similarly on $B$. Thus two intact sites on opposite sides
partitioning the marks between them give
$$
                         |D|\le p,                          \tag{2}
$$
since they require $W+2$ distinct names outside $D$.

* For sides of sizes three and three, there are six ways to
  give two marks to each. Each of the twelve sites occurs only
  once in these comparisons, so at least one comparison is intact.
* For sides of sizes four and at least three, with the four-set
  denoted $X$, suppose all four columns $V_i(X)$ on $X+i$
  are intact. For **each** $i$ we can take the other three
  marks with a pair in the opposite side when that side has
  size four, since there are six pairs. At size three some $i$
  works, since there are twelve choices of $i$ and a pair.

Call a pair of four-sets tight when $P(X)=P(Y)=C$ has size $p$
and both sides have intact columns. Then the ordered vectors
$V(X),V(Y)$ determine one another given the opposite side and $C$.
More precisely, for any pair $T\subset Y$ for which the site with
the other three marks is intact, the complement $K_i(T)$ of its
palette has size $p+1+e_i$ and
$$
             K_i(T)= C\ \dot\cup\ V_i(X),\qquad
             P(T)\subseteq K_i(T).                         \tag{3}
$$
Indeed it contains both disjoint sets on the right. For every $i$
such a pair exists. The two vectors differ, since equal vectors
would have pairwise disjoint entries by comparing different marks
across the sides, requiring $W+4$ names outside $C$. Orient each
tight pair by a fixed total order on these vectors. In particular
**fixing one side fixes the sign** among all tight completions.

## Local fillings

Use the [dual cell construction](three-marks.md#one-extra-symbol)
over $\mathbb F_2$. At $(A,B)$ allow positive ordinary names from
$P(B)$ and negative ones from $P(A)$. Allow one auxiliary symbol
$*$ in the signs of all tight extensions, ordered with $A$ on
the first side. For each distinct missing ordinary site or
damaged one-mark site add one symbol for its ordinary trace $R$,
of size five or four. Allow its positive sign if
$A\subseteq R$, $B\cap R=\varnothing$, and the negative sign
by reversal. These permissions descend to all subfaces. No
trace symbol can have both signs at a nonempty face.

Fillings use no opposing signs of the same symbol in a simplex.
Here are the details to specify the chain map. For a nonempty
signed face $\sigma$ set $d=m-|\sigma|$. Its dual cell has
dimension $d$. On faces with an intact ordinary site in a side,
send the barycentric subdivision to signed ordinary names, choosing
one such site with the corresponding sign at each vertex. Nested
faces give compatible signs by disjointness. Use the resulting
image chains, with choices reversed on opposite faces. On all other
faces proceed in decreasing face size, filling the sum of the
chains on immediate enlargements. This sum is a cycle, since
enlargements by two vertices occur twice, with even augmentation
when $d=1$. All facets of the source already have an ordinary
choice unless a side of size five was omitted, since every six-set
contains a retained site. In dimension zero take any permitted
vertex if the ordinary choice failed.

As in [the rule for an omission](ordinary-holes.md#a-separate-symbol-for-a-missing-site),
a trace symbol gives a cone, as do any unequal lists of positive
and negative symbols. Otherwise, if the common number of symbols
is less than $d$, the required boundary is zero by dimension.
All fillings are made in opposite pairs.

It remains to check the dimension inequality with equal lists
and no trace symbol. Both sides now have size at most four and
any four-set side has intact columns. Write $s=|A|+|B|$.

* At $s=8$ use (2). Equality at $p$ gives a tight pair with
  just one sign of $*$, already handled. At smaller common
  size no tight extension exists.
* At $s=7$ use (2) and the fixed four-set side, so $*$ cannot
  have both signs. Here $d=p+1$.
* At $s=6$ two triples give (2), enough even with both signs
  of $*$. With a four-set side at most one sign is available.
  The common ordinary size is at most $p+1$, since $p+2$
  would need $\lambda_v\ge1$ at each of six points.
* At $s=5$ the common size is at most $p+2$ by the same
  count. For equality all five losses occur at the top sites.
  With a four-set side there is again at most one sign. With
  sizes three and two a tight extension $(X,Y)$ would have
  $C\subset D$ with $|D\setminus C|=2$. Use a pair from
  each original side in (3). All the complementary sites
  are intact, so every column on both four-sets would
  contain $D\setminus C$, impossible across distinct marks.
  Thus the common size including $*$ is below $d=p+3$.
* At $s=4$ an ordinary list of common size $p+3$ would cost
  at least eight top losses. For $s\le3$ even $|O|+1\le
  p+4$ suffices.

## Counting facets at singleton faces

The resulting equivariant chains give a map of the fundamental
cycle to the signed target on $O$, $*$ and $h$ trace symbols.
Here $h+\sum\lambda_v\le5$. If $\sum\lambda_v\ge3$ the number
of target symbols is at most $m-5+1+2=m-2$. Otherwise it is at
most $m-6+1+5=m$. The [alternating-word parity](rainbow-pairs.md#signed-faces-and-alternating-words)
requires at least $m$ symbols, and at equality the image cycle
is the **entire target sphere**. Indeed the two hemispheres at
each successive dimension have a common equator. Starting at
augmentation one and applying the end-deletion identity to
their images gives odd degree in the top dimension.

Equality requires $h=5$, $|O|=m-6$ and no top loss. Demand all
ordinary symbols negative and $*$ positive in a target facet.
A positive singleton $v$ could not supply it, since
$|P(v)|\le m-7<|O|$. At a negative singleton $v$ every trace
symbol has its sign forced, negative exactly when $v\in R$.
Specify the first trace sign to be negative. There are sixteen
possible choices of the other four signs, and **at most five**
singletons in this first trace. Some target facet is therefore
absent from every top cell. This contradiction proves the result
for $n\ge14$.

## Through thirteen

At ten through twelve, Erdős–Ko–Rado gives at least
$\binom n5-(n-10)\binom{n-1}4$ losses, respectively 252, 252
and 132. At thirteen, strip a star class by consuming a mark
there or deleting its unmarked center. Thus we can assume
maximal nonstars. The Hilton–Milner cap 461 gives at least
$34(3+W)-198$ losses, enough for $W\ge3$. At $W\le1$ there
are at most four names. Make all five missing sites unstable
on a cycle and use Schrijver. For $W=2$, one of the five
classes has size at least
$\lceil(1287+990-5)/5\rceil=455$. The [class bounds](five.md#normalization-and-capacities)
give at most 442 outside Hilton–Milner. Replace that class by
the star at its center, adding at most one loss, and strip it.
On twelve points use 132. At thirteen with one unit left make
[six sites unstable](cycle-cover.md#theorem) and use Schrijver.

## Simultaneous deletion

In a rank-five saving with no losses, let $X$ leave at least ten
points and at most four marked points outside it. Any
$|X|+e(X)+1$ specified classes must together have at least **six**
members avoiding $X$, counted with multiplicity. Indeed delete
the specified classes and the points of $X$ and apply the theorem.

For a five-set $X$, write $P$ for its full palette. Those classes
contribute nothing off $X$. In particular at most four classes
outside $P$ can each have at most one member avoiding $X$.
More exactly, if $|P|=1+e(X)+a$, at most $4-a$ such classes
are possible (and $a\le4$). There is no need to assume that
the exceptional members intersect or that their centers are distinct.
This extends the [one-color repair of five intersecting exceptions](thirtyfive.md#four-distinct-intersecting-exceptions)
in the indicated support range.

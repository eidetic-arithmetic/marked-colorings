# The full price using only sites meeting both groups

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Split thirteen points into $V$ of size eight and $T$ of size
five. Retain only five-sets meeting **both** groups. Give the
points of $T$ arbitrary nonnegative integral weights of sum $W$.
For demand $1+e(S)$ on the retained sites the price in intersecting
families is exactly **$W+5$**.

For the upper bound use one star at each point of $T$, plus
the weighted stars. For the lower bound suppose $W+4$ families
suffice, minimizing $W$. We may put $T$ itself in every family.
The [five-pair theorem](paired-thirteen.md#theorem) gives at least
four positive weights. We will use it again after erasing a unit.
All additional finite checks below run with
`leancap-run python3 -B mixed_thirteen.py`.

For a class $F$ put $L=495-|F|$, its **charge**. At each point
of $T$ there are 494 mixed sites through it. Thus
$$
           \sum L\le495(W+4)-1230-494W-(W+4)=746.              \tag{1}
$$
An exception at a center means a member missing that center.
The usual degree and shadow theorems on thirteen apply to these
families, which need not be maximal.

## Deleting a center

At a point $v$ delete $v$ and $1+e_v$ classes with that center.
On twelve points the remaining classes number $3+W-e_v$.
By [ten losses on every matching](ten-losses.md#theorem), every
perfect matching must retain at least ten entries from the deleted
exceptions and the pure five-sets of $V$ still present. Retention
means containing no matching edge. Count repetitions among
exceptions.

Bound an exception list by $a$ individual sites and the extensions
of $q$ four-sets. Put $h=a+6q$. A retained four-set has just
four retained extensions.

* **Center in $V$.** Pair the remaining seven ordinary points
  and five points of $T$ using just one crossing edge. No pure
  site survives. For a uniform such matching the retention
  probabilities at sites having $1,2,3,4$ points of $T$ are
  $32/175,8/25,8/35,0$ respectively. Thus a single list with
  $h\le13$ is impossible, since $8a/25+4q<10$. Also one can
  prescribe any single edge.
* **Center in $T$.** First pair the eight ordinary and four
  remaining points of $T$ internally. No pure site survives.
  The retention probabilities are at most $8/21$ for a site
  and $4/7$ for a four-set. So a combined $h\le26$ is impossible.
  With an internal edge prescribed the two bounds become $4/7$
  and $6/7$, so the expected number is at most $4h/7$.

These probabilities follow by using
$2^s\binom{m/2}s/\binom ms$ for $s$ points in a group of $m$,
conditioning first on any prescribed or crossing edge. For
example with one prescribed edge in the second case a set
meeting that edge once has one fewer point to test in its group.

### Two traces and one further list

At a center in $T$, two prescribed triples can always be hit
while allowing **four arbitrary individual sites**, or **all
extensions of a four-set and one further site**. One of the two
triples may instead be a prescribed pair inside $T$. Here and
below hitting means placing a matching edge inside the trace.
The goal is at most nine retained entries including pure sites.

Choose an internal edge in each trace. If equal or disjoint,
complete internally. Otherwise a common edge, if available,
also suffices. In the remaining case choose the first edge in
the prescribed pair if there is one. The other triple meets
this edge once, leaving two points to pair. This works internally
unless those points form a crossing edge. Use that crossing
edge and finish with exactly one further crossing edge. There
are now three ordinary pairs, so exactly eight pure sites survive.

The six points yet to be paired split as five and one, or three
and three. Use a uniformly random completion with one crossing
edge among the six. Every triple of the six survives with
probability strictly below $1/2$. In the first split this is
$2/5$ by unrestricted pairing. In the second it is zero or
$4/9$, according as all three are in one group or not. Each
individual site not already hit has at least three free points.
Thus some completion keeps at most one of four sites. For a
four-set not yet hit, prescribe any edge between two of its at
least two free points. Either split still permits completion
with one crossing edge among the six.

## Large classes

Call $L<90$ large. Take a maximum-degree center and write $g$
for the number of exceptions. By the
[small exception calculation](large-thirteen.md#the-cost-of-each-group-of-exceptions)
$g\le9$. The center must be a positive point of $T$, by the
deletion test for just one class. We cannot have $g=0$ by
minimality of $W$. Nor can $g=1$, by
[ordered repair](repair.md#one-exception), since an exception
contains an ordinary point and the site obtained by replacing
it by the center is available, possibly $T$ itself.

Each large class can be charged to one of the following rows.

| Lower bound on $L$ | $a$ | $q$ | $h$ |
|---:|---:|---:|---:|
| 53 | 2 | 0 | 2 |
| 62 | 0 | 1 | 6 |
| 72 | 3 | 0 | 3 |
| 81 | 4 | 0 | 4 |
| 81 | 1 | 1 | 7 |

In particular the last row uses only one outlier. The test
`large` in [the checker](mixed_thirteen.py) takes the same
1204 prefixes as the cited calculation and counts the largest
number of exceptions through a four-set. For $g\ge3$ and
$L<72$ it also verifies that **all** exceptions share a four-set.

### A unit with four positive points costs at least 72

Let $x$ be this unit center and $z$ the point of $T$ with weight
zero. Pair $x,z$ and pair $V$ arbitrarily. At least two exceptions
must survive **every** such pairing. Indeed delete the class
and erase the unit at $x$. A lone surviving exception $E$ can
be repaired. If tight, choose an ordinary $v\in E$ and a color
on $E-v+x$ absent at $E$, by the larger demand there. Give it
$E$ and remove its members disjoint from $E$. All removals
contain $x$ and none was in the deleted class. This works even
if $E-v+x$ was not retained, since we have the original cover.
The [five-pair theorem](paired-thirteen.md#theorem) with the
three remaining positive points now gives a contradiction.

For $g=2$ both exceptions would each have just one ordinary
point, since we could pair any two. They share $T-x$. In general
if all exceptions share a four-set $R$, it has at most one
ordinary point by the same pairing. At most one positive point
other than $x$ lies outside $R$. Use
[repair through a common trace](repair.md#exceptions-through-a-common-trace)
at $R+x$. There can be at most one survivor $R+y$, since
$e_y\ge1$ is necessary. This survivor can again be repaired
at an ordinary point. Thus $L\ge72$.

### Large centers fit their weights

Let $j$ be the number of classes of charge at least 90. Then
$W\le10$ by (1), and there are $W+4-j$ large classes. Write
$x_v$ for their number at $v$ minus $e_v$, so $\sum x_v=4-j$.

First $x_v\le1$. Otherwise delete $e_v+2$ large classes there,
$v$ and one ordinary point. This leaves $W-e_v+2$ colors on
eleven points, requiring [at least 85 losses](losses-eleven.md#theorem).
Only 21 pure sites remain. Since $e_v+2\le W-1$, there are at
most 63 deleted exceptions if $W\le8$. For $W=9,10$ the same
bound follows from the table by summing $a+8q$ over the deleted
classes, charging at least 53 for every other large class and
90 for each small one.

If $x_v=1$, then $e_v\ge3$. Indeed three large lists have
combined $h\le21$. For $j\le2$ we need at least $4-j$ such
points, forcing $W\ge4+2(4-j)$. Together with
$90j+53(W+4-j)\le746$ this leaves only $j=2,W=8$ with two
triple marks and two units. Each surplus then uses four large
classes. Their total charge is at most $746-180-6\cdot53=248$.

In general the $1+e_v$ classes at a surplus cost at most
$$
              746-90j-53(6-j)\quad (j=3,4,5,6)
$$
since $W-e_v\ge3$. For $j\ge7$ just $746-90j$ suffices.
Thus a surplus has budget at most 317. The table gives
$h\le26$ except for $(a,q)=(3,4),(0,5)$, both costing more
than 280. This also covers the preceding budget 248.

For five four-sets an internal matching retains at most two,
since $5\cdot4/7<3$. For four we can always hit at least
three. Ignore any four-set with at least three points of $T$
since it is hit automatically. A four-set with two points of
$T$ can be hit by their edge. If all four have this form,
one of the three internal pairings on $T-v$ hits at least two,
and an ordinary edge hits another. Otherwise we may hit one
such prescription on $T-v$ and choose two further ordinary
edges. For the latter choices at least one of the two ordinary
traces may be taken of size at least three, so disjoint or
equal edges suffice. If all four have at least three ordinary
points, hit any three ordinary triples. If two share a pair
choose it and then hit the third. Otherwise any $s$ of the
triples have union of size at least $3s-\binom s2\ge2s$,
so use Hall's theorem. The resulting loss counts are at most
eight or $4+3$ respectively. This excludes every surplus.

## Four classes after paying for the marks

We have $j\ge4$. Suppose $j=4$, so all marks are paid exactly.
Replace the large classes by stars. Then four classes cover
ordinary demand except at the pure sites and the exceptions.
The budget for the large lists is $746-360=386$.

Leave one uniform point of $T$ single, pair the other four
internally and likewise pair $V$. Use the
[cycle completion bound](cycle-cover.md#pairing-first).
A retained site costs two, or one if it contains the single
point. A retained four-set costs three, or two if it contains
that point. A total of at most eleven guarantees a cycle with
all six edges hitting, between the edges themselves and their
completion, every prescription. All pure sites are already hit.

For a set with $r$ points of $T$, the probability of avoiding
an edge in $T$ and the probability of doing so while using the
single point are respectively
$$
 (1,1,4/5,2/5,0,0)_r,\qquad (0,1/5,2/5,2/5,0,0)_r
 \qquad(0\le r\le5).
$$
Multiplying by the ordinary retention probabilities gives
expected costs at most $24/35$ and $12/7$ per site and
four-set respectively. So $2a+5q<35$ suffices. The cycle
contradicts Schrijver's theorem on the stable five-sets.

The table check `charges` gives $W=5$ and large charge at
least 377 whenever $2a+5q\ge35$ within budget. In this one
case choose the cheapest of the four remaining classes. Its
charge is at most $\lfloor(746-377)/4\rfloor=92$. It will
be handled by the same deletion as below, with at most two
large classes at any point and all weights paid.

## The next classes

We need the following list bounds at a maximum-degree point
of a class of charge $L\le111$. A **triangle** here allows at
most one member failing to use two of its three defining points.
At any of the three centers we may therefore prescribe the
opposite pair and allow one individual exception.

* Either we have a triangle, or a list with $h\le13$, or a
  common triple up to one outlier.
* For $L\le101$ the middle alternative can be taken with
  $h\le5$.
* For $L\le97$ outside the triangle case we can use at most
  nine sites or a triple through **every** exception.

Here are the details. By the
[378-member theorem](wide-thirteen.md#theorem), outside the
triangle case $g\le37$ and for $11\le g\le37$ there is a pair
in every exception. For $20\le g\le37$ a third point occurs
in at least $g-1$ exceptions by the
[two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
with the extra slope $(0,5)$. The two common points then give
the desired triple with it.

For $14\le g\le19$ remove the two common points. The remaining
triples on ten points forbid at most $g+111$ four-sets, by
disjointness from at least one triple. In `middle` run the
[greedy prefix test](thirteen.md#small-exception-lists) with
the first triple fixed. At each prefix check whether on the
prefix together with the whole remaining pool one of these works.

* A single point occurs in all but one triple.
* One pair covers all but seven triples.
* Two pairs cover all but one triple.

It suffices to try a first pair in the first triple, then a
second in one of the first two uncovered triples. These are
just sufficient tests. Even if they miss a possible cover we
continue searching. The six prefix counts are
4910, 4812, 7165, 8028, 13144, 13640. Restoring the two
common points gives a triple missing at most one, or at most
$6+7$ or $12+1$ units of $h$. For $g\le13$ the individual
sites suffice.

For $L\le101$ use the stronger 105 row of the 378-member
theorem, including its proof of a common triple throughout
$11\le g\le37$ at that charge. At $L\le97$ it remains to
check $g=10$, where the earlier greedy test uses 308 prefixes
and finds a triple with no outlier.

## Fitting the final centers

For $j\ge5$, choose the $j-3$ cheapest small classes. The large
classes leave only $j-4$ units unpaid. The following table
gives upper bounds on the charge of **every** chosen class.
Digits represent the positive weights. The last column is the
limit if some double has just one large assignment, when this
is possible.

| Weights | $j$ | Limit | Partly paid double |
|---|---:|---:|---:|
| 1111 | 5, 6, 7, 8 | 110, 105, 101, 96 | |
| 1112 | 5, 6, 7 | 101, 97, 92 | 96, 92, — |
| 11111 | 5, 6, 7 | 111, 101, 92 | |
| 1122 | 5 | 93 | — |
| 11112 | 5 | 97 | 97 |

Indeed $90j+53(W+4-j)\le746$ gives $W\le6$. Put $n=W+4-j$
and let $u$ be the minimum number of large classes forced to
unit centers for support four, using $u=0$ for support five.
Then the bound is
$$
              90+\lfloor(746-90j-53n-19u)/4\rfloor,
$$
since the last selected class and the three after it incur
at least the same excess above 90. To test a particular double
center fix the number of large classes there before counting
the forced units. The check in `charges` also gives that
every double has at least one large assignment, and is fully
paid when $j\ge7$. For $j=4$ use just the one class of charge
at most 92 from the remaining case above.

Any chosen class with center in $V$ can be deleted there by
the [single-class tests](#deleting-a-center). This includes a
triangle having even one defining point in $V$. Thus all triangle
points lie in $T$.

### Collisions

One chosen class alone at weight zero is impossible. At a unit,
two classes give a contradiction in any of these cases.

* Two lists with $h\le13$ have combined $h\le26$.
* A triple or a pair inside $T$, with one outlier, can be hit
  by prescribing one internal edge. A further list with
  $h\le13$ gives total expected losses at most $1+4\cdot13/7<10$.
* For two traces with at most one outlier each, use
  [two traces and one further list](#two-traces-and-one-further-list)
  if at most one trace is a pair. Two identical pairs use one
  edge.

At a double with two large classes any one chosen class can
be deleted together with them. Indeed the two large classes
have combined $h\le14$ and we have either $h\le5$ or one
internal edge to prescribe with one outlier.

At a partly paid double we will only need the case of **two
chosen nontriangle classes** beside one large class. They have
charge at most 97. Use the last list bound above. With two
short lists the combined $h$ is at most $9+9+7=25$. With one
triple prescribe an internal edge, leaving $h\le16$, with
expectation at most $64/7<10$. With two triples there are no
outliers from them. The large class gives at most four sites
or one four-set and one site. This is exactly the
[two-trace test](#two-traces-and-one-further-list).

### Choosing triangle centers

For $j\le6$ at most two units remain unpaid by the large
classes. Any triangle could be deleted at one of its three
points already fully paid, using only the large classes there.
Without triangles the chosen centers cannot fit. At a first
excess the preceding collision tests apply.

For $j\ge7$ first assign all chosen nontriangles. The same
tests apply at a first excess. Every double is already fully
paid by large classes. Thus any triangle left must use only
still free unit points, since at any other point it could be
deleted together with the classes assigned there. If $r$ units
remain, there are $r+1$ selected triangles and $r\le4$. Since
$\binom r3<r+1$, two of the triangles must use the same three
points. At one of these unit points they have the same opposite
pair and can be deleted together. This final contradiction
proves the theorem.

## Consequence for the three-name obstruction

In the [five-mark problem](five-squares.md#theorem), fix the
$W+1$ names $L$ at $T$. **Every eight ordinary points** require
at least four names outside $L$ on mixed sites alone. Thus for
any three-name list $C$ the four-sets $X$ with
$O\setminus C\subseteq P(X)$ cannot include all four-sets of
any eight points. Otherwise every mixed site there has its
ordinary part contained in one such $X$ and hence uses only
$L\cup C$.

At a [rainbow pair](sphere-parity.md#the-parity-to-test)
$X,Y$ with $P(X)=P(Y)=K=O\setminus C$, some name of $K$
must occur at a mixed site with ordinary part meeting both
$X$ and $Y$. That ordinary part has size at most four and
meets every ordinary site of its name.

In particular a nonempty collection of these pairs with
[symmetric directed coefficient](sphere-parity.md#the-directed-coefficient)
cannot be supported on just eight points. For a pair on
eight points, delete one point on each side. The resulting
two triples have just two possible extensions on this ground,
obtained by replacing or exchanging those points. Even parity
requires both. Repeating exchanges gives all complementary
splits, contrary to the first conclusion.

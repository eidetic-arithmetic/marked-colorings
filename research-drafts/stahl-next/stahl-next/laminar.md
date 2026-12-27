# Nested exceptions at a marked point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [minimum-mass first failure](heavy.md#theorem) for the last
rank-five residue, a point of weight five requires $14\le n\le24$.
Consequently it suffices to prove
$$
\begin{aligned}
 \chi_{26}(KG(n,5))&=6n-8 &&(14\le n\le24),\\
 \chi_{21}(KG(n,5))&=5n-8 &&(25\le n\le36).
\end{aligned}
$$
This is a joint reduction. The [previous step](link.md#theorem) bounds
the maximum weight by five. Completing all weights to the stated cap
by stars gives the indicated fold.

For weight five at $x$, let $q$ be the mass off $x$ **in this note**
and $z$ the number of positive weights off $x$. The available palette
has $b=n-4+q$ names. At 24 only $(q,z)=(2,2),(4,4)$ survive.
At 23 only $(1,1),(2,2),(3,2),(3,3),(4,4),(5,5),(6,6)$ survive.
Run `leancap-run python3 -B laminar.py` for the new prices and the
weight-five link tests. [The full calculation](five.py) also replays
the class bounds from [the heavy-mark proof](heavy.md#two-four-sets-suffice-above-triangle-size)
and [the link proof](link.md#keeping-the-number-of-exceptions-in-the-price-table).

## A nesting lemma at any one point

Fix a point $x$ in a cover by intersecting families on a common
uniform ground. Allow arbitrary integer demands. On sites off $x$
trim service to equality and write $H_i$ for the sets retained in
color $i$ there. Among covers choose the sorted list of the sizes
$|H_i|$, in increasing order, lexicographically least.

**Whenever $H_i\cup H_j$ is intersecting, one of the two families
contains the other.** Otherwise replace the smaller by their
intersection and the larger by their union. On sites through $x$
do the reverse, giving the former the union and the latter the
intersection. Both families remain intersecting, all counts are
preserved, and the sorted vector decreases.

Now include all possible sites through $x$ in each color and then
enlarge to maximality. In the application all $H_i$ are nonempty
since no color can be star-contained. Let $L_i$ be their intersections
of points. These are precisely the sets of neighbors of $x$ in
the final transversal-pair graphs. Indeed for $y\in L_i$ we included
every site through $xy$. No site missing that pair can be added
since it would miss one of those extensions. A site in $H_i$
missing $y$ precludes the pair from the start.

Thus the nonempty $L_i$ form a **laminar family**. Any two that meet
are nested, since their exception families can be united and are
therefore nested in reverse order. Each inclusion-maximal set $L$
defines a block of all indices with $\varnothing\ne L_i\subseteq L$.
Take a smallest $H_i$ among those with $L_i=L$. It is contained
in every family of the block. Each of its members was served in
every color of the block **before enlargement**. Hence the block
size is at most the minimum demand on its members. In particular
it is at most $1+q$ in this problem. If all marks off $x$ are at
a single point $y$, a block of size at least two has $y\in L$.
If there are two unit marks off $x$, a block of size three contains
both of them in $L$.

The lemma needs only one specified $x$. We do not assume the same
cover has been put in this form simultaneously at different points.

## Repair and the preliminary list

Use the usual [maximal nonstar classes](five.md#normalization-and-capacities).
Set $K=K_n=\binom{n-1}4-\binom{n-4}4+\binom{n-4}2$.
Here $q\le11$ by the mass bound. For a class with four leaves at
a marked center, [one-trace repair](repair.md#exceptions-through-a-common-trace)
requires some extension of the four leaves with weight at least
the center weight. If only one such point exists, each leaf must
also have at least that weight, or the last survivor can be repaired.
Thus at $x$ there must be at least two further points of weight
five and $q\ge10$. Five leaves at $x$ are impossible by
[single-exception repair](repair.md#one-exception).

For $n\ge15$ a class larger than $K$ with three leaves at $x$
has its maximum degree there. Indeed its chosen maximum-degree
center has at most $n-4$ exceptions, so cannot miss any transversal
pair. The exceptions have the form $T+uv$ for the common triple
$T$, with all tail edges $uv$ met by two points. Using those
two points with $T$ gives the [two covering four-sets](heavy.md#repair-with-two-four-sets).
After processing their common colors, every surviving tail carries
weight at least one by [the surviving-tail inequality](link.md#repair-at-weight-six)
with $h=5$. At fifteen use the alternative bound $h+11-n=1$
when $q\le5$. This small-order application is needed only for
$q<2$. If the surviving tails share a point, the preceding
one-trace argument again requires $q\ge10$. Therefore for $q<2$
there is no such class. For $n\ge23,q\le6$ there must be at least
two other marks outside $T$. At fifteen with $q=0$ even two
arbitrary covering four-sets are impossible by the alternative
bound.

Run the [link tests](link.md#two-uses-of-the-link-price) with
$h=5$, total demand $\binom n5+(5+q)\binom{n-1}4$ and link demand
$6\binom{n-1}4+q\binom{n-2}3$. The routine `at_five` uses just the
preceding exclusions and gives the four-leaf allowance for all
$q\ge10$. Use the [HM count](link.md#budgets-before-restriction)
without assuming a tie, omitting the count for $q=11$. At fourteen
require at least two marks off $x$ by the [two-mark theorem](two-fourteen.md#theorem).
This leaves $q\le6$ throughout. In particular every $L_i$ now has
size at most three. The routine `possible` checks all $n,q$ and
lists every remaining support size $\lceil q/5\rceil\le z\le q$.

## Forced sites and prices

For the rest take $n\ge23$. A site is ordinary if it avoids all marks.
Set $m=n-1-z$. Make a graph on these $m$ points from the ordinary
transversal pairs of every class. Price each required membership
by its layer. Raise the price on independent ordinary five-sets
to $S=10^6$. If $O$ is the usual ordinary price, also credit $P$
per ordinary pair to each class. This adds at least
$$
              \min_G((S-O)I_5(G)+P|E(G)|)
$$
to the required bill, using [balanced unions of cliques](five.md#single-demand-certificates)
as in `profile`. All members forced by transversal pairs are present.
In particular ordinary forced members cannot use the raised price.

The routine `patterns` lists the possible graphs. Use the bounds
$T_t$ for $t$ pairs in a star and $K$ for a triangle, including
$T_0$ for no pairs. In a star, record the center type and the leaf
counts $(h,k,u)$ at $x$, other marks and ordinary points respectively.
In a triangle use its three vertices instead of leaves. Skip the
second description of a single pair through $x$. A five-leaf star
at a mark has no ordinary leaves. A four-leaf star at a mark
other than $x$ needs a mark outside the center and leaves, and
at least two such marks if there is an ordinary leaf. These are the
repair tests above. The routine `forced` counts all extensions in
each layer by including the center and subtracting sets avoiding
all leaves, or by including at least two triangle vertices.

Any forced service beyond demand can be subtracted from the
available bill at its layer price. Indeed the total bill counts
every membership, and the price at any one site is constant
across the colors there. We will use this only on disjoint layers.

## Just one mark

For $q=0$ use prices $X\ge S$ through $x$ and $O\le S$ elsewhere.
Write $c=|L_i|$. The total of $c$ is at most $m$ by nesting.
At most **four** classes have $c\ge2$ or have $c=1$ and just two
exceptions at $x$. Otherwise choose five, drop them and erase
all five mark units. To make every exceptional site unstable,
first prescribe one edge in each of the $k$ chosen $L_i$ of
size at least two. These edges form a matching. Add an edge
within each of at most $2(5-k)$ individual five-sets. For $k\le2$
the [linear forest schedule](five.md#a-general-cycle-lemma) works,
and otherwise at most eight edges in total suffice so every
remaining step works directly. Complete to a cycle. The remaining
$n-9$ colors contradict Schrijver on the stable five-sets.

Let $g$ be the number of ordinary forced members and $M$ the
class bound, using $K$ in place of $T_3$ at $x$. Give each class
allowance $(M-g)X+gO$ before pair credits. For a unique pair
through $x$ put $B_0=\binom{n-2}3$. Use these three allowances instead.

* Two exceptions at $x$ cost $(T_1-2)X+2S$.
* Two at the opposite endpoint cost $(B_0+2)X+(T_1-B_0-2)S$.
* Otherwise both endpoints have at least three exceptions.
  The [sharp cross-intersection sum](cross-four.md#theorem) gives
  $(B_0+D_4(n-2))X+3S$.

The [price rows](laminar.txt) start with $n,q,z$. For $q=0$ the
remaining entries are $X,O,P,A,B,H$. Subtract $Ac$ from each
class, $B$ for each class in the four-class limit, and $H$ per
HM class. Subtract the corresponding worst totals $Am$, $4B$
and $H(n-13+\mathbf1_{n>28})$ from the required bill. The routine
`alone` checks that the resulting requirement is strictly greater
than $b$ times the largest adjusted allowance.

## Several marks

For $q>0$ the row gives $2(z+1)$ layer prices, then
$P,A,B,H,p_1,\ldots,p_5$. The first $z+1$ layers contain $x$
and the others avoid it. In each part use $i=0,\ldots,z$ other
marked points. With $j$ indicating $x$, the layer demand is
$$
 \left((1+5j)\binom zi+q\binom{z-1}{i-1}\right)\binom m{5-i-j}.
$$
Use zero for impossible binomial coefficients. All prices lie
between zero and $S$. Pay for the forced members at layer prices
and the rest of the class bound at $S$. For a star centered at a
mark with a marked leaf, every remaining member also contains a
mark. Use the largest price on marked sites for these members.

For three leaves $T$ at $x$, try size at most $K$ and, if at
least two marks lie off $x+T$, also size above $K$. In the latter
case pay $S$ for at most $n-4$ additional members off $x$ and
the maximum link price for the remaining allowance through $x$.
When $q=z=2$, among additional members through $x$ pay this price
for at most $\binom{m-5}2$ and use the maximum link price with
another mark for the rest. Indeed the surviving tails in
[the repair step](#repair-and-the-preliminary-list) have no common
point and each uses at least one of the two marks. If a tail uses
both, no four ordinary points avoiding $T$ hit all tails. Otherwise
they must include at least two distinct ordinary endpoints, giving
the indicated bound outside the triple.

Discount by $H$ for each HM class and charge back at most
$H(s-1+\mathbf1_{s>16})$ with $s=n-12$ if $z\le4$ and
$s=n-12+q$ otherwise, by the [HM count](link.md#budgets-before-restriction).
Discount each pair from $x$ to an ordinary point by $A$ and
each pair from $x$ to another mark by $B$. Each point occurs
at most $q+1$ times by nesting. For $z=1$ at most two ordinary
points can occur more than once since the only repeated block
contains the other mark and has at most three points. Thus
$m+2q$ suffices for the ordinary count. For $q=z=2$ use the
sharper charge below.

### Two further unit marks

Write $X_0$ for the price on $x$ with four ordinary points.
Count each ordinary point by the number of colors containing
its pair with $x$. For $r$ the sum of these multiplicities and
$E$ the forced excess above six on this layer, we need an upper
bound on $Ar-X_0 E$.

At most one point has multiplicity three. Its block includes both
marks and therefore no other ordinary point. Use $t=0,1$ for
its absence or presence. All other points have multiplicity
zero, one or two. Write $s$ for the number of singles and $d$
for the number of doubles. Partition the doubles by block.
Let $d_i$ be the positive block sizes among them, each at most
three. For a tuple of sizes write $e_j$ for the elementary
symmetric function of degree $j$.

Choose ordinary points from **different blocks**, so their forced
colors are distinct. Four doubles cost two excess memberships.
The triple point with three doubles costs three. Each single
with three doubles costs one, and with the triple point and
two doubles it costs two. Thus a lower bound is
$$
  2e_4+3t e_3+\sum_{\text{singles }v}
         \left(e_3^{(v)}+2t e_2^{(v)}\right),
$$
where the superscript omits the block of $v$. To minimize the
last sum fill the available slots in blocks with the most doubles
first. Indeed omitting the larger of two entries leaves the smaller
elementary symmetric sums by comparing their terms on the
remaining entries. There are $3-d_i$ slots in such a block.
Enumerate the counts of threes, twos and ones in the partition,
then all $s\le m-t-d$. The routine `heavy_profiles` keeps the least
lower bound for each $r=s+2d+3t$.

### The other unit layers

Use the discounts $p_i$ only when $q=z$. Fix one of these unit
marks $y$ and use sites with $y$ and four ordinary points, priced
$Y$. In each color group the ordinary neighbors of $y$ together.
A group of size $a$ forces one membership on every four-set
meeting it and earns discount $p_a$. A star at $y$ gives a
single group of its ordinary leaves. A star at an ordinary point
gives a singleton at every marked leaf other than $x$. A triangle
gives a group of all its ordinary vertices at each such mark.
The layers for distinct marks are disjoint and also avoid $x$.

Let the group sizes at $y$ be $a_i$ and $r=\sum a_i$.
If $r\le m$ the smallest forced excess above two is attained by
disjoint groups. To see this, move one copy of a repeated point
to an unused point. Pair four-sets exchanged by the transposition.
For a set of three other points, if it meets the moving group
nothing changes. Otherwise at the repeated point coverage before
the move exceeds that at the empty point by at least one.
Transferring one unit cannot increase the summed positive parts.
Sets using both points or neither are unaffected.

For disjoint groups the excess is
$$
 (m-r)e_3(a)+\sum_i\binom{a_i}2 e_2(a_{\ne i})+2e_4(a).
$$
The terms count three groups and an unused point, three groups
with a doubled choice, and four groups. For $r>m$ use instead
$$
 \max\left(0,\ \sum_i L_{m+1}(a_i)-2\binom m4\right),
 \qquad L_N(a)=\binom{N-1}4-\binom{N-1-a}4 .
$$
The last expression is positive before clipping for $r>m$ in
our range. Indeed $L_{m+1}(a)/a$ decreases for $1\le a\le5$,
and $m L_{m+1}(5)\ge10\binom m4$ for $m\ge16$.
We check $p_a\le Y L_{m+1}(a)$. Therefore the total discounts
minus $Y$ times this last lower bound cannot increase once the
total size is above $m$. Enumerate all nondecreasing lists
through the first step exceeding $m$ in `unit_profiles`. Charge
back the maximum net discount once per remaining mark.

### Comparison

The resulting required bill must be at most $b$ times the largest
adjusted class allowance. The routine `several` checks the reverse
strict inequality for each listed row. These are integer tests.
The smallest margin for the 103 rows is $5201790$ at
$(n,q,z)=(25,2,2)$ in scale $10^6$.

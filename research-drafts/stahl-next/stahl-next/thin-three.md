# Three marks with one pair of columns removed

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $m\ge9$ ordinary points and three designated points $1,2,3$
of arbitrary nonnegative integer weights of sum $W$. For demand
$1+e(S)$ on five-sets the price is still **$m-5+W$** under all
three changes together.

* Omit every site with marked part exactly $\{1,2\}$.
* Omit the sites $X+3$ for any intersecting family of ordinary
  four-sets $X$.
* Fix three ordinary points $H$. On each of the three sites
  containing all marks and two points of $H$, lower demand by one.

The upper bound uses ordinary coloring and stars. For the lower
bound suppose $p+2+W$ names suffice, $p=m-8$. Use the
[three-mark proof](three-marks.md#what-is-needed-from-the-marked-sites).
We check all of its inputs, including the small ordinary orders.

## Comparing just one column

Choose one ordinary name per ordinary site. Write $P(A)$ for the
names chosen off $A$, and $V_i(X)$ for the actual names at $X+i$
for an ordinary four-set $X$. For an ordinary triple $D$ let
$K_i(D)$ be the complement of the names at $D$ with the two marks
other than $i$. For **both** $i=1,2$ and $X$ disjoint from $D$,
$$
      P(D)\cup V_i(X)\subseteq K_i(D),\qquad
      |K_i(D)|\le p+1+w_i,\qquad
      |V_i(X)|\ge1+w_i,\qquad V_i(X)\cap P(X)=\varnothing .
$$
In particular $|P(D)\cap P(X)|\le p$. If this intersection
contains a $p$-set $C$, then $V_i(X)=K_i(D)\setminus C$.

Give a disjoint pair $X,Y$ of four-sets with common list
$P(X)=P(Y)=C$ of size $p$ a sign by comparing **just**
$V_1(X),V_1(Y)$ in a fixed total order. They differ. At least
one of $X,Y$, say $Y$, has column three intact. If the first
columns agreed, then
$$
                 V_1(X),\quad V_2(X),\quad V_3(Y)
$$
would be pairwise disjoint by cross-comparison. These need
$W+3$ names outside $C$, where only $W+2$ exist. Keeping either
side fixed fixes the opposite first column by the triple rule
above, so the sign is constant.

Disjoint triples with the same list of size $p+1$ cannot extend
to such a pair. The one extra name would be forced into
$V_1(X)$ and $V_2(Y)$. This gives the three required comparisons,
including the exclusion of equal lists of size above $p$ on
a four-set opposite a triple or four-set.

## The ordinary lists

For $|A|\ge2$ we have $|P(A)|\le p+1$ unless $A\subseteq H$,
when the bound is $p+2$. This follows by using an intact pair
of $A$ with all three marks whenever possible. Thus whenever
both sides have size at least two, **equal** lists have size at
most $p+1$, by disjointness.

In the [signed cell construction](three-marks.md#one-extra-symbol)
the checks at total sizes six through eight now apply unchanged.
At size five one side contains a pair outside the three damaged
pairs, giving at most $p+1$ ordinary names in a common list.
At sizes three and four a side with at least two points gives
at most $p+2$. Including the extra symbol still gives strictly
fewer than $m-s$ names at each of these total sizes $s$.

It remains to check
$$
                  |P(\{v\})|\le m-4,\qquad |P(\varnothing)|\le m-2 .
$$
Use the [core count](palette-growth.md#common-points-of-a-color).
On $N=m-1$ points after deleting $v$, each further deletion leaves
at most $N-6$ names, except that two may leave one more each.
Suppose there are $r=N-6+t$ names, $t\ge4$. A core is the
intersection of the sites with a name. The sum of core sizes
is at least $tN-2$. Thus the sum of deficits $5-|I|$ over cores
$I$ is at most $5r-tN+2\le N-8$.

For $8\le N\le10$ this allows only deficits totaling at most
two. A name with deficit $j$ covers at most $\binom{N-5+j}j$
sites. Already at $r=N-2$ these cannot cover all sites, and
larger $r$ gives negative total allowance. For $N\ge11$ the
number of cores of size at least three is at least
$(tN-2-2r)/3\ge t+4$. Delete a point losing $h\ge t$ names.
At least $t+4-h$ of the indicated cores remain if this number
is positive. Suppress that many, at most four, by prescribing
edges of a cycle as in the core count. At most $N-10$ names
remain on the stable sets of $N-1$ points, impossible.

For $v\notin H$ use also the [original bounds](three-marks.md#the-last-two-palette-bounds).
At $m=9,10,11,12$ these give $3,5,6,7$ respectively on a
singleton deletion, and at $m\ge13$ they give $m-6$.
If $r=m-1$ names occur on the whole ground, summing losses
over deletions as above now allows total core deficit at most
$1,8,9,10$ respectively, and at most one for $m\ge13$.
Each additional name reduces this allowance by $m-5$.

Here are details for these small totals. For $m\ge10$ use
Erdős–Ko–Rado to cap even deficit five at $\binom{m-1}4$.
Thus up to replacing deficit five by four the successive gains
in capacity are nondecreasing. At eleven and twelve the maximum
capacity at $r=m-1$ is bounded by $2\cdot210+7+7$ and
$2\cdot330+36+8$ respectively, both insufficient. At ten the
only potentially sufficient case has two singleton cores.
Their stars together cover at most $252-56$ sites, leaving too
many for the other seven names of deficit zero. With at most
one singleton and no empty core even $126+56+6+6<252$.
An empty core consumes five units, leaving at most three.
At nine and from thirteen on, a total deficit of one plainly
fails. The smaller allowances for larger $r$ fail as well
(at ten through twelve they are at most three, and at most one
extra name is possible). This proves the two bounds. The
[alternating count](three-marks.md#one-extra-symbol) gives
the contradiction.

## Six-point blocks of unit centers

In a minimum-mass saving at $n\ge12$ with $z=6,7,8$ positive
points, **fewer than $z-3$ distinct unit marks can be centers
of Hilton–Milner classes**. The other weights are arbitrary.

Indeed choose $z-3$ such centers and one maximal class per
center. At a center $x$ the one exception $E_x$ lies among the
positive points by [repair](repair.md#one-exception). The
six-sets $B_x=E_x+x$ agree. To see this, if $y$ is a chosen
center in $E_x$, its class serves $E_x$ since $E_x,E_y$ meet.
It also serves $E_x-y+x$ by equal-weight repair. That site must
be $E_y$. Different blocks would therefore omit all chosen
centers of each other. Each group has at least $(z-3)-(z-6)=3$
chosen centers, too many for two groups.

Erase the chosen classes and their units. The only possible
losses, one each, are $B-x$ for the common block $B$. Three
positive points remain.

* At $z=6$ use the three removed centers as $H$.
* At $z=7$ call the two remaining marks in $B$ points $1,2$.
* At $z=8$ call the remaining mark in $B$ point $3$. The
  affected four-sets are in a common five-set.

Each case contradicts the theorem.

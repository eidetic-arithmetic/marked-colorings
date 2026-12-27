# Ninety with arbitrary exchanges at a common four-set

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color the five-sets on twelve points with three colors,
different on disjoint sets. At each miss label each exterior pair
by the color of the other five exterior points, blank at a miss.
A rainbow triangle makes the miss active. Assume at an active
miss that every vertex sees two labels and that vertices missing
different labels have a labeled pair. Use the missing labels as
the three exterior colors.

At an active $C$ choose representatives $T$, one per exterior
color, giving an opposite four-set $B$ outside $C\cup T$.
Join active misses differing in one point if they have a common
opposite four-set. These are the
[effective exchanges](Effective-Links.md#a-list-theorem-without-a-swap-condition).
Call a component mixed if some edge changes an exterior color at
a common exterior point.

**If the members of every mixed component have four points in
common, then there are at least 90 misses.** There is no
restriction on the pair colors at such a component. The
components preserving the exterior classes may have any size
or common intersection. In particular, under the exterior
hypothesis alone any counterexample must contain a mixed
component with at most three common points.

Assume at most 89 misses. Components without a color change
will be called regular. The matching charges below are in
units of $1/600$ as in [the row proof](Active-Row-Closure.md#the-four-sources-of-charge).
The required sum is at least 146.

## Mixed shapes and charges

For a mixed component write $A$ for its common four-set,
$W$ for the other eight points and $Z$ for the $n$ points
giving its members $A+t$. Thus $Z$ is a local component at
$A$. It has at least three points, since the
[loss argument](Effective-Links.md#proof) puts any point
changing color in $Z$. Conversely, the table of internal
pair colors on $Z$ cannot be constant, by the exterior
constancy in that proof.

Write $J$ for the members, $K$ for all their opposite
four-sets and $M$ for the mandatory misses in the
[one-point count](Effective-Links.md#one-varying-point).
In particular $M$ includes
$$
                Y=\{B+y:B\in K,\ y\in A\}.
$$
The other sites of $M$ are $J$ and the $p$ sites $W-T$
for transversals external to $Z$. Each $B\in K$ has either
three or four colored extensions. Indeed all its colored
extensions avoid $A$ and every choice of one per color
gives a member of this component. Two different components
cannot use the same opposite four-set.

For $n\ge5$ use [large links](Large-Links.md#result).
These components have average saving at least 1934 per member.
They also have at least 61 mandatory sites meeting $A$
in one or four points, by the four remaining profiles in
that proof.

For $n=3,4$ use the same [local enumeration](Large-Links.md#enumerating-the-local-colorings),
discarding constant internal pair colors. Give a shape the
index $100n+i$ with $i$ starting at zero in the full list
of [shapes](large_links.py) for that $n$, before discarding
constant colorings. This gives seven shapes for $n=3$ and
twenty-two for $n=4$. Write M before an index to denote the
shape.

Use only the same-class erasures at the members. The
[initial upper charges](Isolated-Exteriors.md#the-prices)
at $511,421,331,322$ are respectively
$$
                      -3086,\quad2674,\quad6514,\quad12514 .
$$
Here we reverse precisely at $421$ omitting representatives
of the two smaller classes. For each $B$ used twice, with
members $A+t,A+u$, take the two other representatives $v,w$.
If the omission $vw$ is direct at **both** members, subtract
240 from their combined charge. Indeed if $t,u$ are paired
to each other then the two disagreements in the
[square table](Active-Erasure.md#checking-the-tables)
cancel. Both columns are colored and the probability given
this omission is $1/5$ at either member. Each such saving
uses a distinct row, omitted pair and third representative.

Three shapes already save at least 782 per member on
average. The total upper charges at M311, M419, M423 are
$-5658,-5624,-3464$. Call the other 26 shapes the roots.
Their bills are these upper charges increased to zero if
negative. We will exclude every root.

## Regular components and the opposite-site test

The [opposite equivalence](Opposite-Swaps.md#a-single-bit-for-several-representative-triples)
holds at every member of a regular component. Indeed a color
on $B+x$ gives an effective exchange, necessarily preserving
there, and the converse uses only the cross labels. Thus
the full product, mandatory sites and charges of the
[effective exchange proof](Effective-Swaps.md#the-reductions-to-the-four-source-components)
hold at regular components. Its argument on forbidding
activity at certain exchanges to a singleton or pair only
uses preservation of effective exchanges **out of that
product**. For the pair case with five four-classes, its
count at the new active neighbor uses only that a colored
extension gives another miss by exchange.

There is one extra check. The
[opposite-site test](Opposite-Swaps.md#the-finite-test)
itself uses the equivalence at an active forced opposite
miss $D$. We must exclude $D$ being a mixed member in
the seven cases tested there.

In each case let $M_0$ be the mandatory misses of the
product, including the members. If $D$ belongs to a mixed
component, its common four-set $A$ lies in $D$. For every
such $D,A$ count the sites of $M_0$ meeting $A$ in neither
one nor four points. The [checker](mixed_links.py) finds the
following minima.

| Case | 1 | 2 | 3 | 4 | 5 | 6 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|
| Minimum | 53 | 57 | 57 | 55 | 55 | 52 | 38 |

Every mixed component has at least 39 mandatory sites
meeting $A$ in one or four points. Indeed the number is
$n+2\sum p_t+2np$ by the one-point count. It is at least
$11n$, and when $n=3$ either some product is at least
eight or $p$ is positive by parity. This settles the first
six cases and leaves only $n=3,4$ in case 11.
Apply the relative-position check below to the product
in case 11 and all the mixed shapes at $n=3,4$, requiring
a mixed member in $M_0$. The only three surviving positions
use M311. They require 33, 33, 32 extra misses respectively,
beyond the 55 in $M_0$. For each position impose only a
proper partial coloring, the product's mandatory colors and
misses, the extra misses and at most 89 total misses.
Use one of four values on each site and exclude equal
positive colors at disjoint sites. The independent RUP
checks give contradictions.

| Extra misses | Variables | Clauses | Inferences |
|---:|---:|---:|---:|
| 33 | 4492 | 33269 | 2722 |
| 33 | 4492 | 33269 | 2723 |
| 32 | 4901 | 34340 | 2781 |

Consequently among regular components only A through H
of [positive packing](Positive-Packing.md#which-components-need-a-separate-charge)
can contribute positive charges. The same list of weak
savings below 734 applies, namely I, J, K of that proof
and pair trees of three to six edges with fixed four-class.
Here letters identifying products are independent of our
notation for sets.

## Relative positions

Use the three [placement tests](Positive-Packing.md#mandatory-sites-and-relative-positions).
The member lists are disjoint, the union of mandatory
misses has size at most 89, and the forced colored sites
must be compatible after a permutation of the three
colors. In particular a mandatory color cannot meet a
mandatory miss on the same site or have that color on
a disjoint site.

As there, use one bijection per matrix of intersection
sizes between transposition groups. At a mixed component
take all transpositions preserving $A,Z$ and the table of
exterior colors. At a regular product use the groups
preserving each of its three exterior families. For
efficiency put a mixed component on the moving side.
Place its four-set $A$ first, using initial segments of
the fixed groups, then use the intersection matrices on
the remaining eight points. The whole of $A$ is one group
on the moving side, so this is the same reduction. Inverting
the resulting permutations also gives representatives
with the roles reversed.

Here are the preliminary tests at a proposed $A$, before
permuting the remaining points. A possible member $A+t$
must be neither a member nor a mandatory color of the
fixed shape. Require at least $n$ choices and charge at
least $n$ minus the number of choices already missed, or
zero if larger. For an opposite $B$ of the moving shape
require the following.

* The fixed component does not already have $B$ as an
  opposite four-set.
* No $B+y$ with $y\in A$ is forced colored. At least three
  $B+v$ with $v\in W-B$ are free of forced misses.
* The extra cost at $B$ is the number of the four $B+y$
  not already missed. Take first the cheapest $|K|$ such
  costs, then the actual costs under each permutation.

These are valid lower bounds on distinct additional misses
because the sites involving one point of $A$ identify their
$B$, and the members use four points of $A$. The full
placement tests then use all mandatory sites.

## Payments at a root

If any root occurs, select one maximizing $|M|$. Use its
family $Y$ of $4|K|$ sites. We can count a saving of 734
for every site of $Y$ with no tricolored complement to
an extension, subject to subtracting the payments at
members of the other roots and A through H.

Indeed ordinary inactive sites have this saving.
We may use the average saving on a whole active
component for any subset of its members. For I, J, K
of positive packing, the placement test finds no member
in $Y$. A pair tree exception on $t$ edges with fixed
four-class $S$ has $84-3t-4\binom{6-t}2$ mandatory misses.
Its members avoid $S$ and all other mandatory misses
take three points of $S$. Whenever some site in $Y$
avoids $S$, bound the overlap by the number of sites of
$M$ taking three points of $S$ plus the lesser of $t$
and the number in $M-J$ avoiding $S$. The checker finds
the union bound at least 90 throughout. Every remaining
component outside the charged list can pay 734.

Use the [fractional count of usable sites](Positive-Packing.md#a-lower-bound-on-usable-sites)
at this $Y$, allowing a set $N$ of additional mandatory
misses outside $M$. In three cases we also use the
following bound.

### The cost of a lower shadow

At M307, M308 and M310 every $B\in K$ has four colored
extensions. Thus a blank extension of $B+y$, $y\in A$,
must add another $y'\in A$. For each pair $yy'$ take the
subfamily $\mathcal F\subseteq K$ giving such blank
extensions. Every triple $H$ in the lower shadow of
$\mathcal F$ requires the extra miss $H+y+y'$. These
sites lie outside $M=J\cup Y$, and the different pairs
use disjoint sets of sites.

For each pair and each possible size $j$ of $\mathcal F$,
compute
$$
             c_{yy'}(j)=\min_{|\mathcal F|=j}
              |\{H\in\partial\mathcal F:H+y+y'\notin N\}|.
$$
The checker uses all subsets of $K$. Starting with zero
at every budget, for each of the six pairs replace the
array $v$ by
$$
       v_{\rm new}(b)=\max_{c_{yy'}(j)\le b}
                          (j+v(b-c_{yy'}(j))).
$$
Then $v(89-|M|-|N|)$ bounds the number of blank extensions.
Each can disqualify at most two sites of $Y$, so subtract
twice this bound from $|Y|$. At $N=\varnothing$ the three
resulting lower bounds are 34, 26, 8 respectively.

### Several charged components

Apply [the simultaneous partner count](Positive-Packing.md#simultaneous-partners).
Use all partners A through H and all roots of no larger
mandatory miss count than the selected one, including
copies of its own shape. The restriction on mandatory
miss counts applies only to mixed roots. Retain the limit
of three F components, since their fixed deletions have
only the disjoint alternative for active exchanges.
Use each partner's upper charge plus 734 for each of its
members in $M$.

As in the cited count, if a partner occurs choose one
with the largest number of misses outside $M$. Let $N$
be those misses and put this partner in a representative
position. For the other partners take all positions obtained
by expanding by the transposition groups of the selected
root. Keep distinct triples of name, extra miss set and
member set. Bound the maximum total charge over all
sublists with disjoint members, each adding at most
$|N|$ misses outside $M$, with the union of all extra
misses of size at most $89-|M|$. Include the designated
partner and the bill of the root. The count is by recursion
on the next remaining entry. If the fractional usable-site
bound with $N$ does not suffice, repeat the recursion using
the lower shadow with the **union** of extra misses for
each sublist. This last step is needed at nine positions
of M310.

Here are the results for every root with at least one
partner position. The margin in the last column is the
minimum usable count times 734 less the upper charge in
the partner test. The solo count uses $N=\varnothing$.
All 26 roots pass the solo test as well.

| Root | Misses | Bill | Solo count | Positions | Expanded | Margin |
|---|---:|---:|---:|---:|---:|---:|
| M406 | 74 | 0 | 20 | 3 | 36 | 44770 |
| M424 | 68 | 6856 | 40 | 9 | 167 | 19318 |
| M304 | 66 | 1302 | 8 | 13 | 150 | 19980 |
| M417 | 64 | 5656 | 26 | 13 | 150 | 16150 |
| M418 | 64 | 5656 | 26 | 13 | 150 | 16150 |
| M307 | 63 | 21942 | 34 | 18 | 516 | 9334 |
| M308 | 59 | 14982 | 26 | 49 | 1560 | 14826 |
| M310 | 51 | 5142 | 8 | 213 | 13722 | 1236 |

This gives nonpositive total charge whenever a root occurs,
an impossibility. The supplementary checks replay with

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B mixed_links.py --checker /tmp/square_rup
~~~

## The remaining crossings

All mixed components now have average saving at least 782,
so [positive packing](Positive-Packing.md#the-theorem) excludes
the regular products A through D. The
[adjacent H argument](Effective-Swaps.md#two-adjacent-h-components)
also requires only a saving of 734 on components outside
its exceptions and charged list.

Apply [the row proof](Active-Row-Closure.md#the-bills-from-e-and-h)
with sources E through H. Its fixed deletions have no
effective exchange, so only the disjoint alternative is
possible at an active exchange there. This follows by
the loss argument at that deletion alone. Thus all
erasures, inactive payments and the ordinary reserve
apply unchanged. In a crossing the opposite members
are connected by effective exchanges by varying the
representatives at a common opposite four-set. All
crossings to regular components are accounted for as
in that proof.

At a mixed receiver a crossing uses an opposite four-set
with at most four colored extensions. Thus there are at
most two opposite members, with survivor counts $1,1,1$
or $2,1,1$ up to order. H sends no bill and E sends at
most 174 per opposite member. The single chosen source
F or G sends at most $1215/2$ per opposite member in
the [ordinary reserve](Active-Row-Closure.md#a-sharper-ordinary-reserve-for-f-and-g),
or 405 at a nonpreserving exchange. The two bills cannot
coincide. Without such a source there are at most two
E components. With one there is at most one E. Hence the
combined bill per receiving member is at most
$$
                 \max\{348,174+1215/2\}<782 .
$$
The retained mixed components pay this in full. The
resulting nonpositive total contradicts the required
146 units, proving the theorem.

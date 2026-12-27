# Ninety with arbitrary changes on two moving points

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

Partially color the five-sets on twelve points with three
colors, different on disjoint sets. At each miss label
the exterior pairs by the colors of the other five
exterior points, with blanks at misses. At every active
miss, meaning one with a rainbow triangle, assume each
exterior vertex sees two labels and each pair missing
different labels is labeled. Use the missing labels as
the exterior colors.

At an active miss, choose one representative per color.
The remaining four exterior points form the opposite
four-set of this state. Join active misses differing in
one point when they have states with a common opposite
four-set. A component of these effective exchanges is
mixed if any edge changes the color at a common exterior
point.

**If each mixed component has at least three common
points, there are at least 90 misses.** All three colors
may be involved in changes, and exchanges may use either
moving point. We may also allow mixed components with
fewer common points under the alternatives already
covered in [the independent color theorem](Singleton-Factor.md#theorem)
and [the four-class theorem](Four-Pivots.md#theorem).

Assume at most 89 misses. By the
[combination argument](Singleton-Factor.md#combining-components)
we need only price each new component and bound its
incoming bills. Fix such a mixed component $J$ with
intersection $R$ of size three. Write $V$ for the other
nine points.

## The incident edges and opposite sets

Represent the members $R\cup e$ by edges $e$ in $V$.
For $x\in V-e$ write $a(e+x)$ for its exterior color at
$R\cup e$. This is well-defined on triples, even when
more than one edge lies in the triple, by
[symmetry at an exchange](Effective-Links.md#proof).
For every four-set $F\subset V$ let $c(F)$ be the actual
color of the five-set $V-F$, using zero for a miss.
At an edge $e$, if $a(e+x)$ and $a(e+y)$ differ, then
$c(e+x+y)$ is the third color. If they agree, their common color
is forbidden.

For one representative per color $x,y,z$ mark the
five-set $K=e+x+y+z$ as a block, recording that $B=V-K$
is an opposite four-set. The extensions $B+u$, $u\in K$,
have colors $c(K-u)$. **Every** choice of three differently
colored extensions among them forces another member
of $J$, possibly the same one, with those representatives.
Indeed we may change one representative at a time at $B$.
The complementary pair in $K$ must therefore be an edge,
and the three representative colors give three entries
at this edge.

Write $m$ for the number of edges and $d$ for the number
of blocks. Every extension $B+r$, $r\in R$, is missed,
since an exchange cannot remove $r$. The $3d$ misses
are distinct and have one point of $R$. If $w$ distinct
$c(F)$ are forced to zero, we therefore have
$$
                         m+3d+w\le89.                           \tag{1}
$$
Moreover $m\le18$ by [the two-point bound](Effective-Links.md#two-varying-points).
Each edge gives at least five states and each block gives
at most four. The three extension multiplicities at a
block, sorted, must be $111,211,311$ or $221$.

## Required savings

For the earlier [packing arguments](Mixed-Links.md#payments-at-a-root)
a saving of 734 per member on average is sufficient. In
the [last crossing argument](Mixed-Links.md#the-remaining-crossings)
the four possible multiplicities above give these upper
bills per receiving member. Use the
[E and H table](Active-Row-Closure.md#the-bills-from-e-and-h)
and [formula (2) for F or G](Active-Row-Closure.md#a-sharper-ordinary-reserve-for-f-and-g).

| Multiplicities | E | H | Chosen F or G |
|---|---:|---:|---:|
| $111$ | 0 | 0 | 0 |
| $211$ | 174 | 0 | $1215/2$ |
| $311$ | 182 | 0 | 810 |
| $221$ | 174 | 0 | $2835/4$ |

A nonpreserving exchange from the chosen root costs at
most 405 instead of its crossing bill. There are at most
two E components and at most one when a root F or G
is used, by the [source counts](Active-Row-Closure.md#the-four-sources-of-charge).
Thus **992 per member on average** suffices.

## Enumerating the graph

Here is the search in [two_point_components.cpp](two_point_components.cpp).
It branches only on information needed to complete the
component. Use bit masks for subsets. Assignment and
label domains use bits $2,4,8$ for the colors, with bit
$1$ for a miss in a label domain.

Start with a nonpreserving effective exchange. On $V$
take the two edges with masks 3 and 5. The shared point
has mask 1. Set the exchange color to bit 2. At each of
the six remaining vertices the assignments on the two
sides, in color-bit notation, are one of
$$
       (2,2),(4,4),(8,8),(2,4),(4,2),(2,8),(8,2).
$$
Indeed a change between the two nonexchange colors is
impossible by comparing the common four-set label.
Both $(4,4)$ and $(8,8)$ occur since the exchange is
effective, and at least one change occurs. Sort the
six entries in the displayed order and take a minimum
under reversal of the exchange and interchange of
colors 4 and 8. This gives 56 starts.

Maintain the required edges, the triples with assigned
colors, the domains of the four-set labels and the
listed blocks. A recorded edge has all seven assignments
and all three colors present. Record both initial edges.

* When making a triple assignment at an edge, compare
  with all assigned points there to restrict the
  corresponding four-set domains by the rule above.
  At recording check all pairs again, then list all
  blocks given by the representative triples.
* At each listed block use all triples of already
  determined differently colored extensions. Require the
  associated edges and pin the representative entries at
  any such edge awaiting recording.
* If any required edge awaits recording, take one with
  fewest unknown entries, try all remaining assignments
  respecting the comparisons and record it. Return to
  the preceding block test.
* Otherwise, if a face of a listed block has several
  possible labels, choose one of smallest domain size
  and try each of its labels. Return to the block test.

Discard conflicts, empty domains, violations of (1)
and edge counts above 18. The branch agreeing with any
actual component survives. At termination all faces of
listed blocks have determined labels. Thus we have
reached every effective neighbor of every recorded
member, so connectivity gives all of $J$. Keep only
empty common intersection of the edges in $V$.

### Removing previously covered cases

Start with the [same-class charges](Isolated-Exteriors.md#the-prices)
$-3086,2674,6514,12514$ at $511,421,331,322$.
Discard components already saving $992m$. At each block,
compare the first state to all the others on $B=V-K$.
Mark every color entering or leaving at any point there.
These are exactly the colors involved in changes across
the effective exchanges. Indeed states at a block are
connected by single changes of representative, and
along each such change the other representatives retain
their colors. Any change across the edge therefore
occurs in $B$.

An unmarked color splits off [independently](Separated-Factor.md#independent-exchanges).
If its support exceeds its class size, this factor uses
at least one of the two moving points, leaving at most
one in the other factor. Apply the
[independent color theorem](Singleton-Factor.md#theorem).
An unmarked four-class is covered in
[the four-class theorem](Four-Pivots.md#theorem). An
unmarked five-class would leave two singleton colors,
which cannot change across an effective exchange because
the nonexchange singleton has to retain a representative.

For the remaining components sort the rows of three
exterior masks. Try each order of colors. Order the
vertices by their counts of occurrences in the three
classes, trying all permutations on ties. Keep the
least sorted list of rows and discard duplicates.
This uses only permutations preserving the problem.

## Pricing an exchange one representative at a time

In [two_point_components.py](two_point_components.py)
take the same initial charges. Use only the usual
reversal on a $421$ omission in the two smaller classes.
For each state at $B$ write $T=(t_1,t_2,t_3)$, where
$t_i$ has color $i$. Omit the two representatives
other than $t_k$ with a direct choice. The disagreement
at $t_k$ is among the initial charges. If $t_k$ is
paired to $y$ giving a colored extension $B+y$ of color
$i$, use the other state obtained by replacing $t_i$
with $y$. Conditional on the omission, this pairing
has probability $1/5$.

1. If $i=k$, the new omission consists of the same two
   representatives. When it too is direct, the two
   disagreements cancel in the square, saving 120
   for the first row. The columns are colored by the
   two other representatives. If the exchange preserves
   the classes and $t_k$ is a singleton at $421$ or
   $331$, erase the row mark as well, saving another
   120. This is the [true singleton erasure](Shared-Columns.md#a-saving-at-a-common-split).
2. If $i\ne k$, the new omission is $y,t_k$. When that
   choice is reversed, its marked direct opposite is
   the column $B+t_j$ with $j$ the remaining color.
   This saves 120 at the first row by the
   [reversed-column argument](Active-Erasure.md#savings-on-a-component).

These savings are simultaneous. At a prescribed row the
omission and disagreement determine $T$ and $B$, and
the partner $y$ determines the replacement state. Thus
no column charge is subtracted twice. A true singleton
erasure is used only when there is just that one
disagreement, and the reversed rows retain their
required marks. Skip any component now saving at least
$992m$.

## Two ways to force three extra misses

For a remaining component prescribe the members and
all the extensions of its opposite four-sets. The three
colors on extensions by representatives are required,
and no other extensions can be colored since they would
give additional states.

There are two useful layers of five-sets indexed by $r\in R$.
Write
$$
         X_r(q)=(R-r)\cup q,\quad q\in\binom V3,
   \qquad Y_r(B)=B+r,\quad B\in\binom V4 .
$$
For every pair or triple $p$ in $V$ form the list of
colors absent from the prescribed colors on five-sets
in $V-p$. An empty list for a pair requires a miss at
$R\cup p$. For a triple $q$ its list contains every
possible positive color at $X_r(q)$. Prescribe a miss
there if the list is empty and retain each singleton
list as a constraint. Denote the number of distinct
misses prescribed so far by $M$.

Build groups of sites, each requiring at least one new
miss for each of the three choices of $r$. The same
construction is used at all three $r$.

1. For $K\in\binom V5$ **not** a listed block, $B=V-K$,
   consider $Y_r(B)$. For any color prescribed on $K$
   this color is impossible there. For each remaining
   color take a triple $q\subset K$ whose singleton list
   gives that color. If possible, use the group consisting
   of $Y_r(B)$ and all these $X_r(q)$. They cannot all
   be colored, by disjointness from $Y_r(B)$.
2. For a listed block $K$, $B=V-K$, consider the colors
   of the colored $B+x$ with $x\in K$ and $K-x$ itself
   an opposite four-set. If $D=B+r$ were active, each
   such color would prescribe the exterior color at $x$.
   It would also prescribe that color at **both** points
   of $R-r$. Indeed the pairs of $x$ with those points
   have blank labels by the mandatory opposite misses
   at $K-x$. Thus two distinct prescribed colors in this
   test force inactivity, as does one such color when
   $K$ itself has that color, being the label on $R-r$.
   Whenever inactivity follows, for every state at $B$
   with edge $e$ use as a possible group the three
   $X_r(e+t_i)$. If all survived, their colors would be
   the three assignments at the representatives by the
   opposite palettes. This would force activity at $D$.

For clarity the second rule's triples have nonempty lists
before grouping. The site $X_r(e+t_i)$ is a facet of
the corresponding member extended by $t_i$, and every
prescribed color on the opposite side avoids that
assignment.

Only take a group if none of its triples has previously
been used. Different groups of the first kind have
different $Y$ sites, outside all prescribed values.
Thus $g$ groups give $M+3g$ required misses. In the
checker use increasing integer masks of $K$ for rule 1,
keeping the last available triple of each color in
combination order. Then use decreasing masks of $B$ for
rule 2 and the states in generated order. This is only
a greedy choice. No optimality is needed.

## Coloring the remaining cases

Keep the prescribed sites and the singleton list
constraints. Require a proper partial coloring with at
most 89 misses. Apply the
[opposite activity and symmetry tests](Separated-Factor.md#the-six-tests)
to every opposite miss $D=B+x$. A rainbow forces
activity. Activity requires the exterior assignment,
respect for all incident labels, and labeled cross
pairs. The known colors on the representative extensions
at $B$ prescribe their exterior assignments when active
and forbid incident labels of those colors even when
inactive. Thus any fully labeled triangle on three
representatives with different prescribed colors forces
activity. If the prescriptions conflict at a point,
one may simply drop them at this site. The symmetry
comparisons use transpositions preserving the member
set and the prescribed sites, taking the word on actual
activities and miss indicators. The additional group
inequalities are consequences of these preserved data
and the exterior hypothesis.

In each group at each $r$ require at least one miss,
count the misses in unary and omit the first output.
Bound the combined remaining counts and all ungrouped
unprescribed misses by $89-M-3g$. Groups are disjoint,
so this is the required total bound.

## Replay

Use CaDiCaL and the independent ordered RUP checker
[square_rup.cpp](square_rup.cpp).

~~~sh
g++ -std=c++17 -O2 -Wall -Wextra two_point_components.cpp -o /tmp/two_point_components
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run /tmp/two_point_components > /tmp/two_point_components.rows
leancap-run python3 -B two_point_components.py /tmp/two_point_components.rows --checker /tmp/square_rup
~~~

The graph search visits 1,380,767 nodes and reaches
79,502 leaves with empty common intersection in $V$.
It retains 55,139 lists before identifying isomorphic
copies. There are **765** distinct lists. Of these, 513
pay the full required bills, 162 exceed the miss budget
and 90 require the coloring test.

The rows file has SHA-256
`da6d9413d4a4b791c2d7659bac336a7eb68b6337cece460a59541d0d778c7756`.
Use `--list` for the case indices, member counts, block
counts and residual budgets. The replay also accepts
inclusive indices `--start` and `--stop`.

| Members | Contradictions | Verified inferences |
|---:|---:|---:|
| 4 | 3 | 122880 |
| 5 | 10 | 254511 |
| 6 | 8 | 103762 |
| 7 | 11 | 154852 |
| 8 | 11 | 96946 |
| 9 | 12 | 166324 |
| 10 | 16 | 172059 |
| 11 | 17 | 72435 |
| 12 | 1 | 8930 |
| 13 | 1 | 2432 |
| Total | 90 | 1155131 |

Thus every new component is either impossible or saves
at least 992 per member on average. The incoming bills
are paid and the previous packing and crossing arguments
apply. The nonpositive total charge contradicts the
required 146 units, proving the theorem.

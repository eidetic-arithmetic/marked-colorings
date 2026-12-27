# Paying for four remaining prescriptions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

Take a deficient four-set with no five-extension choice at a
minimum-mass first failure on $17$ through $25$ points. Suppose
there are at least four nonsingleton cores, with at least one
of size four. Drop the singleton-core names by the
[paid deletion rule](Upper-25-Deficient.md#keeping-the-incidence-condition-under-deletion).
If this leaves order $l\ge13$ and weight $a\ge2$, the test below
excludes all cases with $a=7$ and forces $a\le6$. For $2\le a\le6$
the table gives the remaining counts of numerical profiles.

## Orders and weights after the deletion

Write $z$ for the original empty-core count and $T$ for the list
of nonsingleton core sizes. The count of names is now $z+|T|$,
with $l=5+z+|T|-a$. A prescribed core whose color has vanished
can use arbitrary replacements for missing points. Thus every
remaining point $y$ still has at least $1+e_y$ incidences with
the prescriptions, and the $z$ other restrictions may be enlarged
by [nonstar completion](retained-five.md#a-restriction-bound-in-every-rank).
The total shortfall of the sizes of the latter from Hilton–Milner
size $H_l$ is at most
$$
 B=zH_l+\sum_{t\in T}\binom{l-t}{5-t}-\binom l5-a\binom{l-1}4 .
$$
Enumerate the starting profiles by the [extension and size
inequalities](Upper-25-Deficient.md#keeping-the-incidence-condition-under-deletion).
The starting weights on the complement range from one through ten.
Exclude any case with a [cycle schedule](five.md#a-general-cycle-lemma)
hiding $4+a$ prescriptions, and require $B\ge0$. This leaves
1,114 rows over all $a$, with maximum $a=7$.

Pay as many weight units as possible by distinct incident
prescriptions. If a subset of the weight units consists of $h$
units at $d$ points, write $h=d+b$ with $b=0,1$. Their underlying
points have at least $2d+b$ incidences with prescribed cores;
each core has at most $\min(d,4)$ of these. By Hall, the unpaid
weight $u$ is at most the maximum of
$$
                     d+b-\left\lceil\frac{2d+b}{\min(d,4)}\right\rceil
$$
over the possible positive subset sizes, and zero. Check each
possible $u$. After payment keep $j=|T|-a+u$ prescriptions.
If the $j$ smallest original sizes allow a cycle schedule hiding
$4+u$, so do the actual remaining ones. Also, if $j\ge5+2u$,
the [pair graph test](Upper-25-Deficient.md#cycle-tests-above-twelve)
applies with $h=5+2u$ edges as long as at least ten points remain
after at most $\lfloor h/3\rfloor$ deletions.

## Reserving four names

Reserve the four largest prescriptions. Assign every other
nonempty prescription to any one of its points at zero cost.
For a target order $s$ of ten, eleven or twelve, find $z+9-s$
assignments among the $z$ completions. This gives $l-s+a$
assignments, enough for the [paid deletion](Upper-25-Cores.md#the-first-deletion)
to $s$ points. The same rule applies since the residual mark mass
is at most seven, so any required padding points can have weight
zero. Then drop the four reserved colors, leaving $s-9+a'$ names
for remaining weight $a'$.

Use five categories of completions. A Hilton–Milner completion
costs one site. A four-leaf completion with two exceptions costs
two sites, and one with at least three exceptions costs a single
four-set. Among the remaining classes, assign those above triangle
size. At order thirteen each has at most nine exceptions. At
greater orders each has at most four exceptions, or a four-set
and at most one further exception. The rest are unassigned.
[Thirteen-point bound](large-thirteen.md#the-cost-of-each-group-of-exceptions) ·
[Larger orders](projection.md#longer-lists)

With
$L_4=\binom{l-1}4-\binom{l-5}4$, the respective size caps are
$H_l$, $T_4(l)$, $L_4+l-5$, $T_3(l)$, and the triangle size.
For the third cap,
if there are $j\ge3$ exceptions their extra tips are distinct.
The members through the center avoiding every leaf must contain
all the tips. Their number plus the $j$ exceptions is at most
$j+\binom{l-5-j}{4-j}\le l-5$.

For the other caps use the [bounds by transversal pairs](five.md#normalization-and-capacities),
taking the maximum with triangle size for category four.
Enumerate the five category counts whose implied shortfall is at
most $B$. In each row, take the required assignments in category
order. The number
of individually charged sites is the number from category one
plus twice the number from category two. Add one four-set per
assignment in category three to those already reserved, and keep
the remaining reserved pairs or triples. For category four check
each possible split between four individual sites and one four-set
with one extra site, or charge nine individual sites at thirteen.
If a reserved core or
an exceptional four-set meets a deleted point, its loss list on
the retained points is empty. It can still be charged as a dummy
prescription of the same size.

On twelve points the [mixed matching table](mixed-lists.md#theorem)
checks whether these lists admit a matching with at most nine
incidences. This contradicts [ten losses](ten-losses.md#theorem).
On eleven or ten points, count all extensions of the prescriptions
and all individual sites. For the fourth category above thirteen
charge $s-3$ per list, the larger of the charges for its two forms.
The thresholds are 85 losses on eleven by [the loss theorem](losses-eleven.md#theorem)
and 126 on ten because each complementary pair needs one more
name than is available.

## Two units on thirteen- and fourteen-cycles

The stable five-sets of an $l$-cycle for $l=13,14$ need at least
$l-7$ names for demand one plus any two units of point weight.
The units may coincide. Use the [stable-set checker](upper25_stable_budget.py)
with python-sat 1.9.dev27. By rotation and reversal it suffices to
put one unit at zero and the other at cyclic distance zero through
$\lfloor l/2\rfloor$. Give each stable site $l-8$ membership bits,
impose the lower demand bound and forbid shared names at disjoint
sites. At one site fix the required number of names by relabeling.

For fourteen, trim each palette to its demand and order the
remaining names by first use. Deleting an unmarked point and
joining its neighbors leaves a thirteen-cycle. All its stable
sites are stable on the larger cycle, and retain both units of
weight. By the thirteen-point case they must collectively use
all six names. Also every name occurs at a site of demand one
on the fourteen-cycle itself. Otherwise deleting that name
still leaves ordinary coverage on the whole stable graph,
contrary to Schrijver's theorem. Add these requirements to
the fourteen-point formula. Glucose 4 gives contradictions,
checked separately by unit propagation in MiniSat 2.2.

| Distance | Clauses at 13 | Additions at 13 | Clauses at 14 | Additions at 14 |
|---:|---:|---:|---:|---:|
| 0 | 3,139 | 101 | 22,095 | 49,685 |
| 1 | 3,103 | 225 | 23,287 | 77,037 |
| 2 | 3,124 | 114 | 22,299 | 9,513 |
| 3 | 3,114 | 230 | 22,389 | 45,494 |
| 4 | 3,118 | 117 | 22,359 | 29,409 |
| 5 | 3,117 | 125 | 22,365 | 31,861 |
| 6 | 3,117 | 107 | 22,365 | 22,406 |
| 7 | | | 22,365 | 19,244 |

Thus when $l\in\{13,14\}$, $a\ge2$, and $z\le l-8$, it suffices
to find a cycle with an internal edge in every prescription. Its
stable sites receive only the $z$ ordinary names, and retaining
two units of demand suffices. Use either the cycle schedule or the
incidence-equality argument below.

## Three units on thirteen- and fifteen-cycles

The same checker proves that three units need at least seven
names on thirteen points and eight on fifteen. There is at most
one double mark. The configurations up to rotation and reversal
are specified by the distance between a double and a unit, or
by three positive cyclic gaps in nondecreasing order when all
three marks are distinct.

On thirteen points use two sets of extra clauses. Each shortcut
deleting an unmarked point contains 36 stable sites, with each
retained point in fifteen. The total demand on that shortcut is
$36+3\cdot15=81$, and every intersecting family there has at
most fifteen stable sites. The checker proves this last bound by
requiring a sixteenth site in an independent set and verifying
the contradiction with 739 checked additions. Hence all six
names occur on each such shortcut. Also each name must occur at
a site avoiding each given mark. Otherwise the corresponding
color is contained in a star there and can pay one unit, leaving
only five names against two units on the thirteen-cycle.

On fifteen points every shortcut retaining at least two units
requires all seven names by the fourteen-point result. If a
shortcut retains three units, then, for each remaining mark,
every name must occur there at a site avoiding that mark. A
color entirely through the mark could again pay a unit and
leave only six names against two units.

The thirteen-point three-unit test has twenty configurations and
5,088 checked additions. The fifteen-point test has twenty-six
configurations and 76,053 checked additions. Together the stable
tests remove forty-two profiles beyond the paid-deletion tests.

## An internal edge for every prescription at equality

Suppose the total prescribed size is exactly $l+a$, so every
point has prescribed degree $1+e_y$. Assume every prescription
has at least two points and that $a\ge3$. One can pay selected
units of weight by prescribed colors and then arrange the ground
on a cycle with an internal edge in every remaining prescription.
At least two units of weight remain. No empty-core color is
used in making the payments.

Consider the graph of the distinct pair prescriptions. The only
point with total prescribed degree above two is a possible
double mark $x$. Pay one unit there by an incident prescription.
If the pair graph contains a cycle through $x$, use one of its
edges. Use an edge occurring just once, which exists since $x$
has at most three incidences. Two distinct cycles through $x$
would require either four edges at $x$ or another vertex of pair
degree at least three. If there is no cycle through $x$
but it has pair degree three, use any incident pair.
After this payment every prescribed degree is at most two and
the pair graph has degree at most two. A cycle through $x$ has
been broken if there was one. Any remaining pair cycle consists
of unit marks having two distinct incident edge prescriptions.
Pay one unit on each such cycle using one of its edge prescriptions.
The cycles are disjoint. If there was a double mark, these
payments cost at most $1+\lfloor(a-2)/3\rfloor$ units. Otherwise
they cost at most $\lfloor a/3\rfloor$. In either case at least
two units remain, and at least three remain when $a\ge4$.

The retained pair graph is now a linear forest. Process the
remaining larger prescriptions. At any point of the next
prescription at most one forest edge can be incident there,
since at most one of its two row occurrences has already been
processed. A path component contains at most two vertices of
degree at most one. Therefore every prescription of size at
least three contains two points in different components, and
we may add their edge. Complete the forest to a cycle. A
stable site cannot contain a retained prescription. A paid
prescription was contained in a star at its center, so ignoring
it only decreases demand by its paid weight. The stable sites
must therefore meet demand one plus the residual point weights
using just the empty-core names.

For two distinct unit marks the same conclusion holds without
payments. The pair graph cannot have a cycle, since at least
three marked points would be needed. For one double mark with
at most two incident pair prescriptions, start with all the
pair edges. Whenever a larger prescription contains the double
mark, use an edge on two of its other points. They are unmarked
and have not appeared previously.

## Replay

Run `leancap-run python3 -B upper25_quartic_budget.py`.
For the stable-set test also run
`leancap-run python3 -B upper25_stable_budget.py` with arguments
`13 2`, `14 2`, `13 3`, and `15 3`.

| Remaining weight | After the paid cycle tests | Excluded | Remaining |
|---:|---:|---:|---:|
| 2 | 48 | 21 | 27 |
| 3 | 160 | 59 | 101 |
| 4 | 261 | 127 | 134 |
| 5 | 154 | 116 | 38 |
| 6 | 49 | 44 | 5 |
| 7 | 10 | 10 | 0 |

# Buying pairs at 39 points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A first failure of the rank-five residue-four price cannot be at
order 39. The [capacity and price tests](five.md#single-demand-certificates)
leave the following twelve profiles there, with $z$ marked points,
total mass $W$ and $30+W$ maximal nonstar families.
$$
 W=z,\quad 1\le z\le7,\qquad\text{or}\qquad
 W=z+1,\quad 1\le z\le5.
$$

[The pair approximation lemma](pair-approximation.md#lemma) allows
us to choose pairs even in a family with no transversal pair. We
can add all extensions of the chosen pairs for a counting argument.
This can destroy intersection, so all removals and structural bounds
are applied to the original classes first.

## Removing marked centers

Stop immediately for $W=z\le3$. In every other case, if a class
has a star of transversal pairs at a marked center with at least four
leaves, remove it and consume one unit of the mark. At $W\ge6$
require five leaves for this removal. The uncovered exceptions
contain all leaves and miss the center, so at most 34 losses occur
for four leaves and one for five leaves. The new profile stays
in the displayed ranges. The total loss is at most
$2+4\cdot34=138$. The other stopping condition is that no such
class is available.

## Up to three unit marks

Give each class a list of pairs as in the pair approximation lemma.
Ignore pairs with both endpoints marked. Pay 1850 for each other
listed pair and one for each individual membership outside the
extensions of all listed pairs. Each class costs at most 9318.

Apply [the graph bill](forty.md#the-graph-bill) with $m=39-z$
ordinary points. The proof needs only the following two facts.

* An independent ordinary five-set must be covered by an individual
  membership or a loss.
* For an ordinary four-set extended by one mark, at most the number
  of listed pairs present, counted with multiplicity, can be paid
  through the lists.

In particular each repeated ordinary edge costs enough to discharge
the reduction in the second-incidence count, since
$1850\ge z\binom{m-2}2$ for these $z$. With the notation of that
proof, [the same two stages of cloning](forty.md#two-stages-of-cloning)
give for each mark
$$
 I_5(G)+1850E+z(1850R+J_1+J_0)
 \ \ge\ (30+z)9318+M_z,\qquad
 (M_1,M_2,M_3)=(850,2223,5562).
$$
Average over the marks. Each counted loss costs at most one and
the resulting inequality is impossible. The ten slopes and the
choices of the [common-neighborhood bound](forty.md#the-second-incidence)
are in [thirtynine.py](thirtynine.py).

## Other stopping profiles

Use [simultaneous crossing prices](five.md#several-simultaneous-unit-marks)
with the [double-mark correction](forty.md#reduction-to-unit-marks).
When two marks form a transversal pair, every membership is on a
set meeting a mark. Thus the full class may be charged at the
marked rate $y$ even for members outside the pair extensions.
The duplicate correction uses the true pairs as before. This
observation is also used by the common checker at higher orders.

For $W=2,z=1$ only, refine the entries for zero or one transversal
pair by [pair approximation](pair-approximation.md#lemma). In the
case of diversity greater than 68 the individual allowances are
9232 and 7258 respectively. Otherwise do one of the following.

* If the point missed by at most 68 members is marked, ignore all
  pairs and charge at most $68\cdot10000+y(T_1-68)$. This uses
  $T_0\le T_1$ and at most 68 ordinary memberships.
* If it is ordinary, add all extensions of the five chosen pairs
  and use the bill for an ordinary center with five leaves and
  up to 68 further members. The marked waste calculation still
  holds because all the counted pair extensions are now available.

The nine integer price rows in `verify` give margins exceeding 2431
before losses in units of the full membership charge. This finishes
the exclusion. Run `python3 -B thirtynine.py` for the checks here,
or compare `python3 -B five.py` with [five.txt](five.txt) for the
complete first-failure reduction.

# No two doubles at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A minimum-mass [first failure](heavy.md#theorem) at fifteen points
has **at most one point of weight two**. With that double there
are four through nine units. Otherwise there are five through
twelve units. All other weights are zero.

Use [the counts by surplus](low-fifteen.md#result). We eliminate
the 33 distributions with at least two doubles. A large class has
size above 726 and is assigned at a maximum-degree point. Write
$S$ for the $s$ points receiving one more assignment than their
weight. Let $D$ be the points with a shortfall and $j$ the number
of small classes. The shortfall totals $j+s-6$.

| $s$ | $j$ | Distributions |
|---:|---:|---:|
| 1 | 5 | 6 |
| 2 | 4 | 16 |
| 2 | 5 | 9 |
| 2 | 6 | 2 |

Run `leancap-run python3 -B doubles_fifteen.py` with the matching
checks used in [the triple-mark proof](triple-fifteen.md#result).

## Nine four-sets in a cycle

**On any ground, all of nine prescribed four-sets can be made
unstable in one cyclic order.** If two sets share a pair, use
that pair and seven four-sets in the
[linear forest schedule](five.md#a-general-cycle-lemma).

Otherwise number the sets 0 through 8. Choose one edge per set
in order, skipping sets already hit. For steps 0 and 1 use edges
disjoint from both sets 7 and 8. Each choice has at least two
available vertices since any two prescriptions meet at most
once. A second edge different from the first always preserves a
linear forest. At step 2 avoid crossing the cut for set 6 and at
step 3 avoid crossing the cut for set 8. This uses the one-cut
option in the schedule, since fewer than four edges precede each
step. Thus at most five edges cross the cut at any of the last
three steps, as also holds at each earlier step. This suffices
to continue the forest. Close its paths into a cycle.

For $s=1$ replace all large classes by stars and delete the
surplus point. The five small classes face ordinary demand on
fourteen points up to large-class exceptions. As in
[the earlier cycle argument](triple-fifteen.md#schedules-with-at-most-one-surplus-point),
choose original large types up to the charge budget of 3003,
paying 275 per small class. Try the possible splits of each
exception list into sites or traces. Whenever there are
Hilton–Milner classes at marks, there are just six marks and
at most four such classes. Thus their exceptions, each using
five marks, have a common pair. The checker `one_surplus` uses
the earlier forest schedule in 536 comparisons and the nine
four-sets lemma in the other two. The resulting stable sites
require six names by Schrijver's theorem.

## Removing a medium class

Now $s=2$. Use the [medium threshold](wide-fifteen.md#theorem)
of charge at most 329 for a small class. Such a class lies in
a triangle or has at most 55 exceptions at a fixed center,
through a triple with at most two outliers.

For $j=4$ all assignments outside $S$ pay the marks exactly.
The original slack above minimum charges is at most 198, so at
least one small class is medium. Replace all large classes by
stars and delete $S$. Three further ordinary classes remain
once we remove this medium class and its center, padding with
an arbitrary point if necessary. Write $a,q$ for the
[allowances of sites and four-sets](surplus-fifteen.md#three-deletions)
for all large classes, spending at most the original slack.
In every comparison
$$
           16a+56q<630,\qquad 7(a+2)+27q\le232.
$$
Thus the [triangle and triple bounds](middle-fifteen.md#three-ways-of-making-a-matching)
both contradict the square-cover inequality.

For $j=5,6$ use the [two-surplus argument](triple-fifteen.md#two-surplus-points).
Suppose a medium class can use a center outside $D$, including
the choice of any of the triangle vertices. Delete that class,
its center and $S$, with all the large assignments at these
points. Pad to three deletions with an ordinary point having
no assignment if the center is in $S$. The twelve remaining
points require ten losses per matching. Now $a,q$ count the
allowances of just the removed large classes.

For the opposite pair of a triangle try $2a+14q\le52$ and for
a triple try $7(a+2)+54q\le236$. Alternatively hit the pair or
triple and $k\le\min(q,3)$ four-sets, charging four per remaining
four-set. For $b=a$ or $a+2$ respectively, the individual sites
are affordable if
$$
 b+4(q-k)<10\qquad\text{or}\qquad
 6b\le H(10-4(q-k)),
$$
where $H$ is the corresponding [mixed frequency entry](no-surplus.md#mixed-prescriptions-on-twelve-points).
The checker `two_surpluses` always finds a contradiction.

Since $|D|\le2$, a triangle always had a choice outside $D$.
Thus all medium classes have at most 55 members off $D$. On
the $n=13-|D|$ points off $S\cup D$, we need at least $\binom n5$
incidences. Charge all large exceptions together at $a+(n-4)q$.
After paying their original charges allow one small class outside
the medium range for every 55 units of slack. These classes
contribute at most 210 each at eleven and 293 each at twelve
by Erdős–Ko–Rado and [projection](projection.md#theorem).
The total is at most 349 at eleven and 535 at twelve, both
insufficient.

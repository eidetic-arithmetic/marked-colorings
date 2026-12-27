# A double needs at least two unfilled units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
with a double mark there are **seven or eight small classes**,
of size at most 726. In particular at least two mark units
remain unpaid after assigning each large class to a
maximum-degree point. There is [just one surplus point](filled-double.md#result).
We exclude the case of six small classes.

Use the distributions from [the surplus count](low-fifteen.md#result).
Write $U$ for the surplus point and $V$ for all points off $U$.
At $v\in V$ write $d_v=e_v-c_v$ for its weight minus its number
of large classes. Call it full if $d_v=0$. There is just one
deficit point, with $d_v=1$. Take maximal classes.

Use the [table of large charges](two-surpluses.md#charges-before-choosing-a-center).
At the double mark disallow a common four-set for the exceptions
at its center. **If there are exactly five marks, do the same at
each unit mark**, by [the three-omission theorem](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
This leaves 80 distributions with nonnegative original slack.

## No choice at the deficit point

As in [the three-center calculation](filled-double.md#result), call
a class of size 672 through 726 medium. Allow all three vertices
as centers in a triangle, with its opposite pair as trace.
Otherwise choose a fixed center with a triple as trace. One
outlier is allowed, or two at extra cost 30. These are the
[original descriptions](wide-fifteen.md#theorem).

If any medium class had a choice at the deficit point, replace
it and all large classes by stars and delete $U$. The five
remaining classes would have to cover all five-sets on fourteen
points up to the exceptions. A cycle making the exceptions
unstable contradicts Schrijver's theorem.

For this cycle try the [large list splits](paid-fifteen.md#charging-the-lists)
at fifteen, counting every Hilton–Milner exception individually.
Include the trace and possible outliers of the assigned class.
Allow the second outlier exactly when at least 30 remains from
3003 after charging all large classes and 275 per small class.
Use the [forest schedule](five.md#a-general-cycle-lemma), or for
one pair or one triple and no other short trace use the
[seven-pair bound](paired-fourteen.md#theorem). In terms of the
remaining $a$ sites and $q$ four-sets these last conditions are
$16a+48q<264$ for a pair and $40a+128q<792$ for a triple.
The function `cycle15` in [the checker](six_double.py) finds a
cycle in every comparison.

## Two triangles and two designated four-sets

Delete $U$, choose a full center for each of two medium classes
and delete the centers, padding to three distinct deletions with
ordinary points if needed. A center at $U$ is free to reuse.
Delete the two medium classes and all large classes assigned to
the deleted points. This deletes exactly three colors above the
weight deleted, so the remaining palette needs
[ten losses on every matching](ten-losses.md#theorem) on twelve
points. Pay only for the exceptions off the three points.

If at least one class has a fixed center, any nominations work
to hit the surviving traces by at most two matching edges.
Two triples admit disjoint or equal edges. A pair either hits a
triple or leaves two points of it free.

**With two triangles one can choose the centers and hit both
surviving traces and any two designated four-sets on the ground
off $U$.** A deletion in a four-set also counts as a hit.

* For intersecting triangles choose a common center for one and a
  different vertex for the other. At most one pair survives.
  After prescribing it each unhit four-set has three or more
  free points. Two such sets admit equal or disjoint edges.
* For disjoint triangles with a designated four-set meeting one
  of them, choose a center in the intersection. Choose any
  vertex of the other triangle. Prescribe both surviving pairs.
  Any other unhit four-set has at least two points free.
* Otherwise the designated four-sets avoid both triangles.
  After choosing any centers and prescribing the surviving
  pairs, hit both four-sets on the free points.

Here a triangle means the full triple of possible centers before
deleting $U$, even if $U$ belongs to it. A pair or four-set lost
in later deletions needs no matching edge. The argument also
works with fewer than two designated four-sets.

### Pricing the exceptions

Let $a,q$ bound the sites and four-sets of the deleted large
classes, including the outliers of the two medium classes in $a$.
Let $q_U$ be the number of four-sets charged at $U$. Use any of
the following contradictions.

* $a+6q\le17$. Use at most two matching edges for the medium
  traces and complete uniformly. A five-set survives with
  probability at most $4/7$, and a four-set with probability at
  most $6/7$ with four retained extensions. Indeed after two
  edges one needs at least three or two points respectively on
  the remaining eight. With one prescribed edge the respective
  bounds are $8/21,2/3$ and with none $8/33,16/33$.
  The expected cost is at most $68/7$.
* For two triples or a pair and a triple, the
  [mixed matching bound](mixed-lists.md#theorem) applies.
* For two triangles, $a+4(q-\min(2,q_U))\le9$. Designate up to
  two four-sets charged at $U$ **before** choosing centers. The
  preceding argument hits them, so only the other four-sets
  can contribute extensions.

In the last case the inequality or the first test must hold
for **every** choice of the two centers. After making the
designated choice one may still use the first test, prescribing
only the surviving triangle pairs. With at most one triangle,
it suffices to find any one choice passing a test.

## Enumerating the choices

Sum the large allowances in `cases` separately over $U,V$.
Write $a_I,q_I,C_I$ for sites, four-sets and thirteen-point
charges of a group $I$. Use [the budget after deletion](surplus-fifteen.md#charging-a-deleted-set)
on fourteen off $U$ including the Hilton–Milner correction. In
this budget charge the surviving classes at their new
fourteen-point allowances, with $a_U+10q_U$ losses at $U$.
Use all sums with nonnegative slack on both fifteen and
fourteen, counting $275,163$ per small class respectively.

Here is a capacity bound for any $j$ small classes and $y\in V$.
Off $U,y$, each has capacity [at most 410](projection.md#theorem).
The available room for reductions of these capacities is at most
$$
 B_y=410j-1287-495(j-5-d_y)-C_V+C_y
                  +a_U+a_y+9(q_U+q_y).
$$
Indeed $\sum_{v\in V}d_v=j-5$ and each unit costs 495.
Keep the surviving large classes and cancel their stars against
the corresponding units. Maximize the right hand side over
portions at $y$ leaving an achievable difference in $V$.

On this restriction a medium triangle offering $y$ has at
most $\binom{11}3=165$ members. A medium nontriangle centered
at $y$ has at most 45. Indeed with at least 21 exceptions use
the common triple and otherwise just count them. Thus the costs
at a full mark are **245 for every offered triangle vertex**
and **365 for a fixed center**.

Try multisets of the following descriptions in `fit`. Keep
every full mark as an individual position. A single additional
position can represent any ordinary point or $U$, with no
capacity restriction and no additional losses. Repetitions of
this position are allowed in a triangle. Use three distinct
vertices for a triangle, or one position for a triple. Keep
centers for every such class and try the pricing tests for each
pair, counting losses at repeated centers just once. Try every
joint portion at the nominated marks compatible with the group
sum for $V$. For the pricing argument to reject a choice of
centers it has to work for every such portion.

| Ground | Triple with one outlier, or triangle | Triple with two outliers | No constraint |
|---|---:|---:|---:|
| 15 | 0 | 30 | 55 |
| 14 | 0 | 18 | 36 |

The entries give extra cost above the minimum small charge.
On fourteen make fresh choices for the classes restricted off
$U$. Use [the descriptions through charge 198](fourteen.md#theorem)
with one outlier through 180. Again a nontriangle has at most
45 exceptions on thirteen since at twelve exceptions or more
a triple is common. For the fourteen-point test first check
both seven-pair inequalities with the loss totals over **all**
large classes, adding two sites for the triple. Thus again no
described class can use the deficit point.

Try descriptions in nondecreasing cost order. Whenever the
remaining budget can pay for unconstrained classes throughout,
accept the partial choice. Otherwise if repeating the next
cost would exceed the budget, stop that branch.

### Replay

Run `leancap-run python3 -B six_double.py` after the
[mixed matching](mixed-lists.md#choosing-a-pool) and
[seven-pair](paired-fourteen.md#completing-a-perfect-matching)
replays at full strength. There are 34630 original cycle tests.
Among 1750 group comparisons the choices fail on fifteen in
1725 and on fourteen in the remaining 25.

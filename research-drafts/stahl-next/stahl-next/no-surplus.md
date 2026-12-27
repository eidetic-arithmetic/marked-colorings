# Every large center fits its weight at fourteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take a [minimum-mass first failure](five.md#normalization-and-capacities)
with demand $1+e(S)$ on the five-sets of fourteen points. Enlarge
each color to a maximal intersecting family. Assign each class of
size above 550 to any maximum-degree point.

**At each point the number of assignments is at most its weight.**
In particular every such class is centered at a mark. By
[the ordinary cycle argument](paired-cycles.md#leaving-only-ordinary-demand)
at least one mark unit is still unassigned. The number $j$ of
classes of size at most 550 satisfies $6\le j\le8$ by enumeration
of the [seven weight profiles](few-units.md#result) with no surplus.
Replacing the assigned classes by stars therefore leaves only
$j-5$ mark units, with the exceptions charged as losses. There
are 43 remaining rows of center counts.

This concerns a first failure with no initial losses. The matching
calculation below works for arbitrary prescribed traces. To replay
the new checks run the following commands in this directory.

```sh
python3 -B wide_thirteen.py
python3 -B mixed_matchings.py
python3 -B paired_cycles.py
leancap-run python3 -B no_surplus.py
```

## Mixed prescriptions on twelve points

Prescribe one internal matching edge in each of $p$ pairs, $t$
triples and $q$ quadruples. The following entries give numbers
of **additional arbitrary five-sets** such that there is a perfect
matching meeting all prescriptions and retaining at most five
of the additional sites. Repetitions are allowed. A dash gives
no assertion.

| $p$ | $t$ | $q=0$ | 1 | 2 | 3 | 4 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 24 | 22 | 18 | 15 | 10 |
| 0 | 1 | 20 | 17 | 12 | 8 | — |
| 0 | 2 | 13 | 9 | 7 | — | — |
| 0 | 3 | 7 | — | — | — | — |
| 1 | 0 | 15 | 13 | 9 | 5 | — |
| 1 | 1 | 10 | 7 | — | — | — |

The [enumeration](mixed_matchings.py) records how many of the
twelve points have each membership vector in the prescriptions.
Append a prescription by splitting every cell, requiring exactly
its size in the new row. Permute rows of the same size and keep
the least cell vector. This covers all possibilities including
coincident traces, since points with the same vector can be
permuted freely. For each possibility take the pool of all $k$
matchings meeting every prescription out of the 10395 perfect
matchings. In every case $k>0$. If $m$ is the largest number
in the pool retaining any one five-set, each entry $h$ satisfies
$hm<6k$. The assertion follows by averaging.

For a large class with $g$ exceptions sharing $s$ points use
$g$ arbitrary sites or, if $s\ge2$, one trace of size $s$.
Count a single exception individually. For $s=3$ and $g=4$ or
$g\ge5$ respectively one can also use two quadruples or one
quadruple plus one arbitrary site, by the
[tail graph argument](paired-cycles.md#leaving-only-ordinary-demand).
Any prescriptions lost on restriction can be dropped or padded.

## Deleting the surplus

Use the [count of large centers](few-units.md#counting-centers).
Suppose there is a surplus $v$. This is the only surplus, with
exactly $1+e_v$ assignments there. The
[cycle proof](paired-cycles.md#leaving-only-ordinary-demand)
gives $j\ge5$. Delete $v$ and its assigned classes, charging their
$E$ exceptions. On thirteen points put $L=495-|F'|$ for each
restricted class. Call the $j$ original classes of size at most
550 small, and use the following costs from the
[restriction bound](retained-fourteen.md#what-a-restriction-to-thirteen-can-retain).

* Each small class costs at least 86. At most $j-4$ cost less
  than 90 by the [six-list argument](few-units.md#when-a-surplus-is-available).
* The other surviving classes cost at least 34 in the Hilton–Milner
  case, 53 otherwise and 63 at a double mark. Use 70 in place
  of 34 if $v$ is marked and exactly six points are marked.
  Indeed every surviving Hilton–Milner center is marked, so its
  exception must contain $v$ by [repair](repair.md#one-exception).
  Its other four points forbid $\binom84=70$ sets through the
  center.

Subtract the latter costs from $693+E$ to get an upper bound $B$
on the small classes' total charge. Call a small class hard if
$L\ge118$. Their number is at most
$$
             t_{\max}=\min(j,\lfloor(B-86(j-4)-360)/28\rfloor).
$$
Each of the others has a choice from the
[378-member theorem](wide-thirteen.md#theorem). Call the case
$g\ge92$ a triangle case and allow any of its three centers with
the opposite pair and one extra site. Otherwise choose its point
of maximum degree. In particular we have at most 37 exceptions
there, either at most ten or all covered by one pair.

A point $y\ne v$ is full if it already has $e_y$ large classes
assigned. **No available center can be full** when $e_y+e_v\le2$.
Otherwise delete $y$, those large classes and the small class in
question. On twelve points this leaves three colors plus the
remaining weight. The [six-list bound](six-centers.md#a-matching-lemma)
handles the at most three original large lists from $v,y$
together with ten sites, or one prescribed matching edge and one
site. This contradicts [six losses on every matching](six-losses.md#theorem).

## Counting away from the possible centers

For a preliminary test let $H$ contain the nonfull points and
points with $e_v+e_y>2$, all off $v$. Use the upper estimate of
one exception for each Hilton–Milner class at $v$ and ten per
other class there. For $m=13-|H|\ge10$ we need
$$
 \binom m5\le E+10\sum_{y\in H}a_y
             +t_{\max}\binom{m-1}4+(j-t_{\max})37,
$$
where $a_y$ is the number of assignments at $y$. Indeed on these
$m$ points the large classes centered there are exactly as numerous
as the mark units and can pay at most star size each. The other
large classes have only their exceptions. Hard classes contribute
at most star size each. Each other small class has at most 37
members left, since in a triangle case all three centers belong
to $H$ and at most one member remains. Reject $t_{\max}<0$ even
when $m<10$.

The [row calculation](no_surplus.py) starts with 139 surplus rows
from the [seven profiles](few-units.md#result) after the earlier
exclusions and $j\ge5$. The preliminary test gives the following
counts by number $d$ of doubles and $i$ of units.

| $d$ | $i$ | $j=5$ | 6 | 7 | 8 |
|---:|---:|---:|---:|---:|---:|
| 0 | 5 | 1 | 1 | 1 | 1 |
| 0 | 6 | 1 | 0 | 0 | 0 |
| 0 | 7 | 2 | 0 | 0 | 0 |
| 1 | 4 | 1 | 2 | 0 | 0 |
| 1 | 5 | 3 | 0 | 0 | 0 |
| 1 | 6 | 2 | 0 | 0 | 0 |

In these rows all nonfull points are unit marks. Use the full
[charge and exception table](link.md#keeping-the-number-of-exceptions-in-the-price-table)
at $v$ and recompute $E,B,t_{\max}$. As usual retain the lower
charges elsewhere and require the total on fourteen points to
be at most 1573. At every full $y$ with $e_y+e_v=3$ use the full
table at $y$ as well. The same deletion now works by mixed
prescriptions on the lists at $v,y$ and one further list. Use a
pair and one more site in the triangle case, otherwise a pair
or a list of up to ten which can alternatively be covered by a
pair and two sites. All 2913 comparisons pass.

Thus we can take $H$ to be just the $j-4$ unit marks with no
assignment. We look for two remaining classes with the same
center there. Deleting that point, those two classes, $v$ and
its assigned classes again leaves just three colors plus the
remaining weight on twelve points.

## Five or six small classes

Here $|H|\le2$, so triangle cases are excluded. Put
$m=13-|H|$. If $m=12$ at least one large class has center on
this ground. Its size here is at most 316. Use Hilton–Milner
when the restriction is nontrivial. If the
restriction has any common point, some original member misses
that point. Its trace of size at most five forbids at least
$\binom64=15$ members of the star. Thus with $t$ hard classes
the preceding count sharpens to
$$
       \binom m5+14\mathbf1_{m=12}\le
          E+t\binom{m-1}4+(j-t)37 .
$$
Let $t_0$ be the least such $t$. Require $t_0\le t_{\max}$.
In every remaining case $t_0<4$.

Order the small classes by increasing charge. The $(j-3)$rd
charge $b$ and the preceding charge obey
$$
 90\le b\le \left\lfloor\frac{B-118t_0-86(j-4)}{4-t_0}\right\rfloor,
 \qquad
 L_{j-4}\le a=\min(b,B-118t_0-86(j-5)-(4-t_0)b).
$$
Indeed reserve $t_0$ hard charges at the end and charge at least
$b$ from the $(j-3)$rd through the last unreserved position.
The upper bound for $b$ is always at most 117. Among the first
$j-3$ classes two therefore share a center in $H$. Their charges
in order are at most $a,b$.

Take the [trace options](wide-thirteen.md#theorem) at these two
bounds, also using the three-site bound below 90. In 27470
comparisons the mixed prescriptions hide both lists together
with the original lists from $v$. The remaining 194 comparisons
all have $j=5$. In this case there is just one mark left after
replacing the surviving large classes by stars. Replace the
cheaper of the chosen two classes by the star at that mark too.
Use the [linear forest](five.md#a-general-cycle-lemma) to hide
all losses on thirteen points. Try all combinations of the
remaining large types within the original charge budget. Caching
identical tests gives 34010 successful schedules. Four colors
cannot cover the stable sets.

## Seven or eight small classes

Here $v$ has two large classes and $B\le660,713$ respectively.
Two triangle cases on the same triple are impossible. Take the
same center in both, prescribe the opposite pair and allow two
extra sites besides the two original large lists.

For $j=7$ there is at most one triangle case since $|H|=3$.
There must be at least four other classes with charge at most
105, since $90+3\cdot86+3\cdot106>660$. For $j=8$ there are
at most four triangle cases. If there are four, each costs at
least 90 by the thirteen-point diversity bound. Each other class
then costs at most $713-360-3\cdot86=95$, and at least two cost
less than 90 since $360+3\cdot90+86>713$. Off $H$ at most
$20+4+2\cdot3+2\cdot37<\binom95$ sites are paid, impossible.
Hence at most three triangle cases occur. There must be at least
five other classes with charge at most 105 since
$3\cdot90+4\cdot86+106>713$.

In either case $j-3$ non-triangle cases of charge at most 105
give a shared center. Each list has at most five sites or a
triple and at most one extra site. All 928 mixed comparisons
with the two original lists succeed. This exhausts the surplus
cases.

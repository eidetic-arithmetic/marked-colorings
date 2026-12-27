# At least five small classes at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
points, **at least five classes have size at most 726**. Use
maximal intersecting classes. By [the count of surplus points](low-fifteen.md#result)
and [the exclusion of multiple double marks](doubles-fifteen.md#result),
at most one mark is double and all others are units. Assign
each large class, of size above 726, to a maximum-degree point.
At most two points have any excess, just one assignment beyond
their weight.

If there are only four small classes, the two surplus points
$S$ both occur and every weight outside $S$ is paid exactly.
This follows by summing the assignment counts minus weights,
which gives $6-4=2$. Let $x$ be the combined weight of $S$
and $z$ the maximum weight anywhere.

Replacing all large classes by stars and deleting $S$ leaves
**ordinary demand on thirteen points** for four small classes,
up to $a$ individual sites and extensions of $q$ four-sets.
Use the [charge and loss table](middle-fifteen.md#the-two-deletions-at-fifteen)
and its enumeration `choices`, distinguishing the two surplus
points. Write $w$ for 3003 less the listed large charges,
so the original charges $1001-|F|$ of the four small classes
sum to at most $w$. Delete either surplus point separately
and use the same [fourteen-point budget](middle-fifteen.md#the-two-deletions-at-fifteen)
for the four restricted charges $715-|F'|$. Write $b$ for the
smaller upper bound on this sum, including the minimum $4\cdot163$.

## Removing one class

First reject $a+3q\le24$ or $q>0$ and $a+3q\le25$ by the
[cycle-cover theorem](cycle-cover.md#theorem). Require $b\ge652$.
In every remaining case $16(a+3)+56q<630$ and $a+3+4q\le41$.
Thus none of the
four classes, even using information on the chosen fourteen or
on fifteen, can lie in a triangle apart from at most three
outliers. This uses the [random choice of triangle vertex](middle-fifteen.md#three-ways-of-making-a-matching).

If some class at a point $y$ has at most $r$ exceptions, reject
when $a+4q+r\le41$. Delete $y$ and the class. If $y$ was already
deleted, use an arbitrary further point. Apply the
[square bound](square-cover.md#theorem) on twelve points.

For a triple occurring in all but $r$ exceptions use the test
$$
 T(a+r,q),\qquad
 T(h,q)\ \Longleftrightarrow\
 7h+27q\le236\quad\text{or}\quad(h,q)=(3,8).
$$
The main range follows from [the same averaging](middle-fifteen.md#three-ways-of-making-a-matching).
If the triple is lost one can prescribe an arbitrary triple.
Here is the extra endpoint. On uniform matchings hitting a
triple, the retention probabilities according to the number
of points in the triple are

| Intersection size | 0 | 1 | 2 | 3 |
|---:|---:|---:|---:|---:|
| Site | $8/63$ | $8/27$ | $16/63$ | 0 |
| Four-set | $8/21$ | $4/7$ | $4/9$ | 0 |

The maximum expected cost for three sites and eight four-sets
at two each is $10+2/63$. Even one entry meeting the triple
other than once makes it less than ten. Otherwise let $u_i,v_i$
count the sites and four-sets respectively meeting the triple
at $i$. Match the other two triple points and complete uniformly.
A site using $i$ survives with probability $8/63$ and another
with probability $8/21$. A four-set using $i$ survives with
probability $8/21$ and another with probability $2/3$. Requiring
cost at least ten gives
$$
                   4u_i+9v_i\le28 .
$$
The three left sides sum to 84, requiring equality throughout.
This forces each $v_i$ divisible by four and at most three,
impossible.

At fifteen call a class of charge at most 329 medium. Each
[medium class](wide-fifteen.md#theorem) uses a triple with at
most two outliers at a fixed center, since triangles are excluded.
At fourteen the [same alternative](wide-fourteen.md#theorem)
holds through charge 198. Thus $T(a+2,q)$ rules out $w<4\cdot330$
or $b<4\cdot199$.

## Counting outside several centers

The centers in a comparison can coincide and can lie in $S$.
After specifying $r$ centers, use any $13-r$ points outside
these centers and $S$. The error from large classes is at
most $a+(9-r)q$ there.

* **Three centers.** On ten points, one remaining class accounts
  for at most 126 sites by complementary pairs. The three others
  must make up the other 126 up to the large-class errors. A
  medium class contributes at most $\binom72+2=23$ exceptions
  there. So does a class on fourteen of charge at most 212,
  by the [size bounds there](wide-fourteen.md#theorem). It
  either has at most eighteen exceptions or a triple with two
  outliers. Thus if $69+a+6q<126$, at most two charges on
  fifteen are at most 329, and at most two on fourteen are
  at most 212.
* **Two centers.** For the other two classes on eleven points,
  [at least 85 sites are missed](losses-eleven.md#theorem).
  In particular two classes having at most eleven exceptions
  each are impossible if $22+a+7q<85$.

Start with lower charges $l_{15}=275,l_{14}=163$. Increase
them as follows by the same size bounds and the one-class tests.

| Condition | $l_{15}$ | $l_{14}$ |
|---|---:|---:|
| $T(a,q)$ and $a+4q+3\le41$ | 282 | 171 |
| $T(a+1,q)$ | 305 | — |
| $T(a+1,q)$ and $a+4q+5\le41$ | 305 | 195 |

With the three-center inequality, require
$w\ge2l_{15}+660$ and $b\ge2l_{14}+426$. Further, if
$b<l_{14}+199+426$ the two cheapest on fourteen have charges
at most 198 each. Indeed the other two charges must exceed
212. If $T(a,q)$ holds, a triple through every exception is
impossible, so these two have at most eleven exceptions each.
Apply the two-center comparison.

## Keeping the marks

For a medium class with center $y$ and $x+e_y\le3$, delete
$S$ and $y$ from the original ground, padding with an ordinary
point with no assignment when necessary. Delete that medium
class and the large classes assigned to the deleted points.
At most five large lists are involved. The remaining number of
colors is three above the remaining mass. Prescribe the triple
from the medium class, or any triple if lost. The
[five-list lemma](triple-lists.md#theorem) also allows the two
outliers, contradicting [ten losses on the matching](ten-losses.md#theorem).

In particular if $x+z\le3$, no class can be medium. Then each
of the four charges on fifteen is at least 330. If
$w<2\cdot330+2\cdot341$, at least three charges are at most
340. The next bound allows 24 instead of 23 exceptions on
ten points, so reject if $72+a+6q<126$.

In the last two comparisons $x=z=2$ and $w<l_{15}+3\cdot330$.
At least two classes are medium and both require the unique
double as center. Off $S$ and this double, take twelve points.
Even two whole further classes are insufficient by
[projection](projection.md#theorem), since
$2\cdot55+2\cdot293+a+8q<792$.

## Charge 340

Every intersecting family of $f\ge661$ five-sets on fifteen
points lies in a triangle apart from at most three members, or
has a center with at most 24 exceptions on **any ten points**
off it.

Use the [variance and shadow argument at fifteen](wide-fifteen.md#the-two-ranges)
with charge 340. For diversity $g\ge222$ the shadow bound
$K(g,9,4)\le340+g$ forces maximum degree at most 342, hence
minimum degree at least $f-508$ by the fourteen-point gap.
The same variance comparison fails with these two bounds.
For $g\le221$ the shadow bound leaves $g\le56$ or $154\le g\le221$.

Use the [two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
with charge 340 on the fourteen points off the center. For
$21\le g\le56$ three points each occur in at least $g-1$
exceptions. This gives at most $\binom72+3=24$ on ten points.
For $154\le g\le221$ two points each occur in at least $g-1$
exceptions. Thus at least 152 exceptions use both points. Two
members through the center missing both would leave at most
$\binom{12}3-K(2,8,3)<152$ possible exceptions using both.
This proves the triangle assertion. Smaller diversities up to
twenty need no trace.

## Replay

Run `leancap-run python3 -B four_small.py` after
`leancap-run bash replay-cycle-cover.sh`,
`leancap-run bash replay-triple-lists.sh`,
`leancap-run bash replay-ten-losses.sh` and the earlier
[ordinary square](square-cover.md#theorem) and
[eleven-point](losses-eleven.md#theorem) checks.

The checker [four_small.py](four_small.py) considers the 459
distributions with units only and the 227 with a single double.
The other sixteen of the 702 distributions with four small
classes were excluded [with multiple doubles](doubles-fifteen.md#removing-a-medium-class).

| First successful comparison | Units | Single double |
|---|---:|---:|
| Cycle | 438565 | 196274 |
| Budget below 652 | 11043 | 11808 |
| Three medium using charge 275 | 13141 | 9487 |
| One class on fifteen | 3236 | 784 |
| One class on fourteen | 101 | 0 |
| Five lists | 357 | 66 |
| Charge 340 | 103 | 0 |
| Three centers with updated charges | 0 | 44 |
| Two centers on fourteen | 0 | 10 |
| Only the double | 0 | 2 |

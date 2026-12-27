# A short list of mark profiles at thirteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

The [collision theorem](thirteen.md#theorem) now eliminates all six profiles below.

To settle every rank-five fold at thirteen points it suffices to prove
$$\chi_{11}(KG(13,5))=31.$$
Here is a sharper description of a possible failure. Take a saving
on thirteen points against $1+e(S)$ with $W+4$ names, minimizing the
mass $W$ of the marks. We can minimize subject to any fixed upper
bound on each mark. Write $z$ for the support size. Then
$$
 (W,z)\in\{(4,4),(5,4),(5,5),(6,6),(7,6),(7,7)\}.
$$
In particular all weights are at most two. Completing each weight
to two with full stars gives a saving at fold eleven. Conversely
the [normalization](five.md#normalization-and-capacities) and
[the twelve-point theorem](twelve.md#theorem) reduce any failing
fold at thirteen to such a marked problem.

Enlarge each color to a maximal intersecting family. Call a class
**large** if it has at least 406 members. At least five classes
are not large. Every large class has a point of maximum degree
at a mark. Pick any such center for each large class. The number
picked at each point is at most its mark. This last conclusion
lets us delete all the large classes at once, leaving only one to
three mark units and structured losses.

The finite tests in [large_thirteen.py](large_thirteen.py) run with
`python3 -B large_thirteen.py` and in [five.py](five.py).

## The cost of each group of exceptions

The [three-mark theorem](three-thirteen.md#theorem) gives $z\ge4$.
No class has a common point. At a marked point remove one unit
and its star, and at an unmarked point delete the point and use
the twelve-point theorem. As usual put $L=495-|F|$ for a color
class, $g$ for its diversity and call the $g$ members off the
chosen center exceptions. The total budget is
$$
 \sum L\le 495(W+4)-\binom{13}5-495W=693.
$$
For $g\ge36=\binom97$,
[Kupavskii–Zakharov, as stated in Theorem 1](https://arxiv.org/pdf/1709.02829#page=1)
at $u=3$ gives $L\ge\binom94-36=90$. For $10\le g<36$
the same bound follows from the Kruskal–Katona four-shadow of
the complementary seven-sets, minus $g$, as in
[the calculation at twelve](twelve.md#how-many-exceptions-can-be-afforded).

Thus each large class has $1\le g\le9$. Moreover its exceptions
can be charged to a row of this table.

| Lower bound for $L$ | Sites or common trace | Maximum number of exceptions |
|---:|---|---:|
| 34 | one individual site | 1 |
| 53 | two individual sites | 2 |
| 62 | common quadruple | 8 |
| 72 | common triple | 3 |
| 81 | common triple | 9 |
| 82 | three individual sites | 3 |

Here is the small classification in `classify`. For each new exception
on the twelve points off the center forbid the 35 four-sets disjoint
from it. If $D$ four-sets have been forbidden then $L\ge D-g$.
Keep only prefixes with $D\le98$, as $D$ never decreases. Fix the
first exception and add distinct exceptions meeting each earlier one.
Points with the same membership vector in the prefix can be permuted
freely. The multiset of those vectors on the proposed five points
therefore identifies a whole orbit of extensions. This gives 1204
prefixes including the first. Test the table for every prefix with
$D-g<90$, using the intersection of the exceptions for the common
trace. In particular $31g\le4L$. The same test verifies that
$g\ge2$ costs at least 53.

## Hiding exceptions at twelve

A collection of large classes with total charge at most 265,
all centered at one point $v$, cannot number $e_v+1$. Delete
them and $v$. The remaining palette on twelve points is one short,
with losses confined to their exceptions. For at most sixteen
exceptional incidences use [four losses on every matching](cube-loss.md#theorem).

Otherwise count $h$ individual sites and $q,t$ groups through
quadruples and triples in the table. To avoid all but three
incidences on one matching, prescribe an internal edge for each
common trace and for $\max(0,h-3)$ individual five-sets.
The loop over table rows with budget 265 gives at most three
prescriptions, or four of which at most one is a triple. Such a
matching always exists. If two prescriptions share a pair, take
it, ignore all prescriptions hit and remove its endpoints from
the others. One remaining set has size at least two. If two
remain they have sizes at least two and three, so we can hit both
by disjoint pairs, or a shared pair. If no prescriptions share a
pair, any $s$ have union of size at least the sum of their sizes
minus $\binom s2$, at least $2s$ in the stated ranges. Hall's
theorem assigns two distinct representatives to each, all different.
Complete the matching arbitrarily. This again contradicts the
matching theorem. In particular a large class cannot have an
unmarked center.

## At least five classes of size at most 405

Write $j$ for the number of these smaller classes. Replace the
large classes by stars. Write $x_i$ for the number of chosen
centers at $i$ minus $e_i$. The $j$ classes now face demand
$1-x(S)$ with at most $H$ individual losses, where
$$
 \sum x_i=4-j,\qquad H\le\tfrac4{31}(693-90j)<126.
$$
Sort $x$ increasingly. An intact complementary pair on the first
ten points gives $\sum_{i\le10}x_i\ge2-j$, so $x_{11}\le0$
and $j\ge2$. On the first $m$ points, where $m$ is the smaller
of $9+j$ and the number of nonpositive entries, we may trim the
remaining marks $-x_i$ to weight $9+j-m$ as in
[batch deletion](five.md#batch-deletion).

**Eleven points.** In fact $w+2$ classes on eleven with any mass
$w$ need at least 70 losses. Otherwise the total shortfall from
star size 210 is at most $69-42=27$. A diversity of at least
eight costs at least 14, by the same shadow test for 8 through
20 and the same diversity theorem at $u=3$ from 21 on. For
diversities below eight the shortfall is at least the diversity.
Thus all but one class can be replaced by stars with at most
27 further losses. The new signed center counts minus marks
sum to one. Their sum on the ten smallest entries is at most
zero, but an intact complementary pair needs at least one,
a contradiction. This rules out $m=11$ since $j\ge2$ gives
$H\le66$.

**Three classes.** Only twelve unmarked points remain, and the
table budget for removed classes is at most 423. A cycle hiding
all exceptions would contradict Schrijver's theorem for the
stable five-sets. The check in `verify` uses one of the following.

* Use the [linear forest schedule](five.md#a-general-cycle-lemma)
  for $h$ individual five-sets, $q$ quadruples and $t$ triples.
  Drop any group giving no loss on the remaining ground.
* A random cycle sees each five-set as stable with probability
  $36/792=1/22$. This works even for exactly 22 losses. If the
  expectation equals one, two of the losses can be stable together
  on some cycle, so some other cycle sees none. Indeed for two
  sets alternate the two differences in a block and separate
  their common points from each other and this block by outside
  points. Repeated losses cause no problem.
* Count the common traces instead, using the stable fractions
  $105/495$ and $112/220$ for quadruples and triples. The expected
  number of stable prescriptions is $(45h+210q+504t)/990$.
* For $(h,q,t)=(10,1,1)$ put a prescribed edge in the triple.
  Choose it inside the quadruple if possible and otherwise outside
  the quadruple. Condition a random cycle on this edge. A five-set
  is stable with probability at most $(1/22)(11/7)=1/14$.
  Indeed under stability a crossing pair has adjacency probability
  $2/7$ versus the unconditional $2/11$, and an outside pair
  has still smaller adjacency probability. For the quadruple
  the probability is at most $105/495$ since the prescribed pair
  is internal or outside. The expected number is less than one.

**Four or more classes.** A positive $x_v$ would give a collection of
$e_v+1$ large classes centered at $v$. For $j\ge5$ the budget is
at most 243. For $j=4$ there are $W$ large classes and at least
$W-e_v-1\ge z-2\ge2$ outside the selected collection. Their charges
leave it at most $333-2\cdot34=265$. Both cases contradict
[the matching calculation](#hiding-exceptions-at-twelve).
In particular all $x_i\le0$.

For $j=4$ we are left with thirteen unmarked points. In every
combination of table rows costing at most 333 the forest schedule
works or there are at most fourteen losses. In the latter case a
random cycle has expected stable loss at most
$14\cdot91/1287<1$. This again contradicts Schrijver. Thus $j\ge5$,
and the total charge bound gives $j\le7$.

## Shrinking the mass

Every one-exception class is centered at a mark and has only marked
points in its exception, by [ordered repair](repair.md#one-exception).
Thus at support at most five every large class costs at least 53.
The inequalities
$$
 90j+53(W+4-j)\le693\quad(z\le5),\qquad
 90j+34(W+4-j)\le693\quad(\text{always})
$$
give respectively $W\le5$ and $W\le8$.

At $W=8$ we must have $j=5$, and all seven large classes have
one exception each. A center of weight two or more would require
at least six points of that weight or higher, which is impossible.
The centers therefore have weight one and are distinct by $x_i\le0$.
This leaves only $z=8$ with unit weights.

For each of these centers $a$ write $E_a$ for its exception and
$D_a=E_a+a$. For any other such center $b\in E_a$, the color at
$b$ serves $E_a$, since $E_a$ meets $E_b$ among the eight marks
and the family is maximal. By [the equal-weight conclusion](repair.md#one-exception)
it also serves $E_a-b+a$. That set misses $b$, so it must be $E_b$.
Thus $D_b=D_a$. Each distinct six-set $D_a$ accounts for at least
five of the seven centers and these groups are disjoint. A single
six-set cannot hold seven centers. This excludes $W=8$ and proves
the result.

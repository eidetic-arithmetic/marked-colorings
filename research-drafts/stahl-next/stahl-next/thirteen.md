# A collision of centers at thirteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every vector of nonnegative integer marks of sum $W$ on thirteen
points, covering each five-set $S$ with $1+e(S)$ intersecting-class
memberships costs exactly $5+W$ colors. In particular
$$
  \chi_{5q-4}(KG(13,5))=13q-8\qquad(q\ge1).
$$
Taking all weights $q-1$ gives the uniform statement. The upper
bound is the ordinary Kneser coloring plus a star for every mark unit.

The proof combines the [six-profile reduction](large-thirteen.md#result)
with a second round of degree bounds. A class can have as many
as 120 exceptions at its center and still be easy to delete.
The useful statistic is the number left after prescribing a pair
in a perfect matching. The finite checks in [thirteen.py](thirteen.py)
use only integer arithmetic and run with `python3 -B thirteen.py`.

## A table for the next classes

Take a saving of minimum mass and enlarge its classes to maximal
intersecting families. Use the notation of the
[reduction](large-thirteen.md#the-cost-of-each-group-of-exceptions).
At a point $v$ of maximum degree in $F$ let $H$ consist of the
$g$ exceptional members missing $v$. Write $L=495-|F|$.
A **triangle** means the family of all five-sets with at least two
points in a fixed three-set. It can use any of those three centers,
with all exceptions through the opposite pair.

For each row at least one of the alternatives holds. The last
column gives a set $R$ and an allowance $a$ such that at most $a$
exceptions fail to contain $R$.

| Charge | Few exceptions | Other possibility | $(|R|,a)$ |
|---:|---:|---|---|
| $L<90$ | $g\le3$ | | $(3,0)$ |
| $L\le99$ | $g\le5$ | triangle | $(3,1)$ |
| $L\le106$ | $g\le8$ | triangle | $(3,3)$ |
| $L\le111$ | $g\le8$ | | $(2,2)$ |

The first row is [already known](large-thirteen.md#the-cost-of-each-group-of-exceptions).
We prove the other rows [below](#excluding-high-diversity).

## Two or three classes at a point

Suppose $e_v+1$ classes have the same chosen center $v$.
Delete them and $v$. On twelve points we have
$W-e_v+3$ colors against the marks off $v$. Every loss comes
from a deleted exception. By the
[matching theorem with losses](cube-loss.md#theorem), **every**
perfect matching must retain at least four of the exceptions,
counted with multiplicity. Here retained means taking at most
one endpoint of each edge.

A random matching retains a particular five-set with probability
$8/33$. With one prescribed edge this probability is at most
$8/21$, and with two disjoint prescribed edges at most $4/7$.
Indeed, with $i$ edges prescribed and no internal edge the set
has $s\ge5-i$ points left, retained with probability
$2^s\binom{6-i}s/\binom{12-2i}s$, largest at $s=5-i$.

* A single class from the table can be hidden down to three
  exceptions. Use a prescribed internal edge of $R$, or random
  matching for at most eight sites.
* Two classes can be hidden if one satisfies the row for 106
  without using the triangle alternative and the other satisfies
  the row for 111. If both have traces, choose an edge in each,
  shared or disjoint since one trace has size three. At most five
  sites remain, with expectation at most $5\cdot4/7<4$. Two
  short lists have at most sixteen sites. For one short list and
  a pair with allowance two the expectation is at most $10\cdot8/21$.
  For a triple with allowance three and a short list choose the
  prescribed edge uniformly inside the triple. For intersection
  sizes $0,1,2,3$ with the triple, the retention probabilities
  are $8/63,8/27,16/63,0$, respectively. Thus even eleven sites
  have expectation below four.
* Three classes can be hidden if all satisfy the row for 99
  without using the triangle alternative and at least one satisfies
  the first row. With three triples prescribe edges in all three.
  If two share a pair, choose it and cover the third triple by
  this pair or a disjoint one. Otherwise any $s$ triples have union
  of size at least $3s-\binom s2\ge2s$, so Hall's theorem gives
  disjoint edges. With two triples the remaining site count is at
  most six, since the first row has zero allowance or at most three
  sites. With one triple at most ten sites remain, and with no
  triples at most thirteen. The matching expectations suffice in
  all cases.

In these assertions all prescribed edges can be completed uniformly.
A triangle whose opposite pair is prescribed contributes no losses.

## Spending the remaining budget

There are $j=5,6,7$ classes with $L\ge90$. The other $W+4-j$
classes are large. They have already been assigned centers within
the marks, leaving $j-4$ unused units. If $z$ points are marked
the total excess of the $j$ charges over 90 is at most
$$
 B=693-90j-(W+4-j)\begin{cases}53&z\le5,\\34&z\ge6.\end{cases}
$$
Use the [six possible profiles](large-thirteen.md#result).

**Unit marks.** For $j=5$ we have $B\le84$. The two smallest
charges among the five are at most 106 and 111 respectively,
since $5\cdot17>84$ and $4\cdot22>84$. For $j=6,7$ we have
$B\le47$ and the $j-3$ smallest charges are all at most 106,
since four charges at least 107 would cost 68 extra.

Use these $j-3$ classes. Any selected triangle must have all
three centers among the $j-4$ unused units. At any other center
it can be hidden alone or with the large class already assigned
there. In the latter case the large class uses the triple or
short-list alternative, and the triangle uses its opposite pair.
Thus triangles are possible only when $j=7$. If one occurs,
all selected triangles use the same three-set. Another selected
class must either have an already occupied or unmarked center,
or share a center with the triangle. Two identical triangles can
be hidden by a single edge. A triangle and a class using the
106 row without the triangle alternative can also be hidden.
This excludes triangles. Now the $j-3$ selected centers cannot
fit the $j-4$ unused units. The resulting collision is impossible
by the single-class and two-class bounds.

**One double mark.** The profiles are $(W,z)=(5,4),(7,6)$.
Here $j=5$ and $B\le39$. The two smallest charges are both
at most 99. Neither selected class can be a triangle. Of its
three centers one can avoid both the double mark and the one
unused mark unit, giving the same contradiction as above.
The two selected centers cannot fit the one unused unit. A
collision at a double mark involves three classes of which at
least one is large. All other collisions need only one or two
classes. This completes the proof from the table.

## Excluding high diversity

Write $K(a,k,i)$ for the Kruskal–Katona lower bound on the
$i$-shadow of $a$ distinct $k$-sets. The number $D$ of four-sets
on the twelve points forbidden by $H$, meaning disjoint from some
exception, satisfies
$$
 K(g,7,4)\le D\le L+g.
$$
Assume $L\le111$, so $f=|F|\ge384$. If $g\ge122$ this inequality
forces maximum degree $\Delta=f-g\le202$ by the finite check
`high_diversity`. Every degree is then at least $f-288$.
Indeed deleting a point and retaining more than 288 members
would leave diversity at least $289-202>28$ on twelve points.
[Kupavskii–Zakharov at $u=3$](https://arxiv.org/pdf/1709.02829#page=1)
gives at most $330-70+28=288$ members there.

Put $N=1287$, $\mu=5f/13$ and let $d_i$ be the degrees. We have
$$
 \frac{330}{25}(66f^2/N-10f)\le
 \sum_i(d_i-\mu)^2\le13(202-\mu)(\mu-f+288).
$$
The upper bound follows by summing $(202-d_i)(d_i-f+288)\ge0$.
For the lower bound let $A$ be the disjointness matrix. Its action
on the indicator of containing a fixed $i$-set is
$\binom{8-i}{5-i}$ times the indicator of avoiding that set.
Inclusion-exclusion therefore gives eigenvalue
$(-1)^i\binom{8-i}{5-i}$ on the orthogonal increment from
$(i-1)$-set indicators to $i$-set indicators. These spaces are
nested by summing extensions. The first two eigenvalues are
$56,-35$, all the rest at least $-10$. The squared norm of the
point increment of $1_F$ is $\sum_i(d_i-\mu)^2/330$, since
the point incidence columns have Gram matrix $330I+165J$.
Apply $1_F^T A1_F=0$ to get the lower bound. The bounds contradict
each other throughout $384\le f\le495$.

## Forcing two or three frequent points

For $17\le g\le121$ the following checks use no family enumeration.

* For $L\le106$ the first shadow bound gives $g\le36$ or
  $g\ge104$. In the first range three points occur in every
  exception. In the second range two points do. In the latter
  case a member through the center avoiding those two points
  would forbid $\binom63=20$ of the 120 possible exceptions.
  Thus all members use at least two points of a triple, and
  maximality gives a triangle.
* For $L\le111$ two points each occur in at least $g-1$ exceptions.
  Their pair misses at most two exceptions.

Here are the details of `force_points`. Use bound $D_*=g+106$ or
$g+111$. If a point lies in $b$ exceptions, at least
$h(b)=K(g-b,6,3)$ forbidden four-sets contain it. At least
$\max(K(b,7,4),K(g-b,6,4))$ omit it. Discard degrees with sum of
these bounds above $D_*$. For two points of degrees $d,b$ and
codegree $r$, split the forbidden sets by their trace on the
pair. For each trace take the largest shadow bound from an
exception type disjoint from that trace. For example the empty
trace gives the maximum of
$$
 K(r,7,4),\quad K(d-r,6,4),\quad K(b-r,6,4),\quad K(g-d-b+r,5,4).
$$
The four maxima must sum to at most $D_*$, as in
`two_point_shadow`.

Suppose only $t$ points reach the target degree $g$ or $g-1$,
fewer than required. Enumerate their degrees $a_i$ with repetition
and the largest remaining degree $d$, at point $u$. The other
$11-t$ points have total degree $s=5g-d-\sum a_i$ and total
codegree with $u$ at least $(4-t)d$. The sum of their $h(b)$
is at most $P=4D_*-h(d)-\sum h(a_i)$. Thus for $x,y\ge0$
$$
 (11-t)\min_{b,r}\big(h(b)-xb-yr\big)
 \le P-xs-y(4-t)d .
$$
Use all possible degrees $b\le d$ below target and all codegrees
passing the two-point test. In every case the sum of degrees is
already impossible, the list is empty, or one of $(x,y)=(0,0),
(1,5),(4,5)$ violates the inequality.

## Small exception lists

For $g\le16$ use the greedy enumeration in `small`. Start with a
fixed exception. Each next exception maximizes the number of newly
forbidden four-sets among the remaining exceptions. Thus after a
step increasing the forbidden count by $a$ to $D'$, each remaining
candidate must have added at most $a$ before the step, and adding
it now must give at most $\min(D_*,D'+a)$ forbidden sets.
Keep only candidates meeting the whole prefix. All these tests are
invariant under permutations fixing the prefix set by set. As in
[the small classification](large-thirteen.md#the-cost-of-each-group-of-exceptions),
try one next exception per multiset of membership vectors.

Stop if the pool is too small or a trace works even on the prefix
together with the entire pool. At length $g$ check all traces of
the required size. The checks for charges 99, 106 and 111 visit
5927, 20814 and 26034 prefixes respectively, including the roots
for each target length. This proves the table.

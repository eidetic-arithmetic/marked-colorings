# Four repair lists on twelve points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take sixteen points with arbitrary nonnegative integer weights $e_i$
of sum $W$. Suppose $7+W$ intersecting families cover the five-sets
to demand $1+e(S)$. Delete a four-set $X$ of weight $h$ and call
the complementary twelve-set $Y$. Pick **any** $4+h$ families.
The following combination of descriptions of their restrictions
to $Y$ is impossible.

* S means at most thirteen members.
* T means all members contain a prescribed triple with at most two
  exceptions.
* P means all members contain a prescribed pair.

Here each restriction has one of the three descriptions and all P
pairs are disjoint from one another and from the T triples. The triples
can meet arbitrarily.

If exactly $7+e(Y)$ families are present on $Y$, **any four of
those** fail these descriptions even allowing P pairs to meet
T triples. This sharper assertion needs only pairwise disjointness
of the P pairs.

## Reducing the number of lists

Put $w=e(Y)$. Keep $3+w$ families on $Y$ and call the restrictions
of the other families the repair lists. Exchange empty retained
restrictions with nonempty repair lists until every retained class
is nonempty. This is possible by the [price at twelve](twelve.md).
There are now one through four positive repair lists by
[the core bound](Lower-Cores.md#theorem).

Some matching retaining at most nine entries from the lists would
contradict [ten losses on a matching](ten-losses.md#theorem).
With up to three positive lists use the
[mixed matching table](mixed-lists.md#theorem) and
[the disjoint pair row](Opposite-Repairs.md#two-exceptional-families-together).
Allow empty S lists to reach three. Three short lists cost at most
39 sites. With one prescription, P needs at most 26 further sites
and T at most 28. With two, PP, PT and TT need respectively at most
13, 15 and 17 sites. Three prescriptions can all be hit, at cost
at most six outliers. Indeed after hitting the disjoint pairs, hit
the triples. Among at most three triples take any shared pair first,
or use Hall's theorem with two representatives per triple when no two
share a pair.

We can now assume four positive repair lists. In particular **any
four** positive restrictions can be used in their place. In what
follows P pairs need only be disjoint from other P pairs.

## A retained class covering the unused points

Write $K_i$ for the core, or common intersection, of each of the
four repair lists. Normalize each description as follows.

* A core of size four or five gives a new description Q. The list
  lies among the extensions of a four-set and is a singleton when
  the core has size five.
* A core of size three gives an exact T. Use that core as the triple.
* With smaller core keep P if given, so its pair is exactly the core.
  Otherwise choose S when possible. A remaining T has its core
  contained in the prescribed triple, since at least twelve members
  contain that triple and four points have only eight extensions.

Let $O=Y\setminus\bigcup_i K_i$. Unless all four descriptions are
P, **when $|O|\ge2$ one retained class has core containing $O$**.

To prove this, take $a,b\in O$ distinct. The $h$ families missing
from $Y$ cannot by themselves cover $X+a$ or $X+b$. None of the
four lists serves either site by intersection. Thus at least $1+e_a$
retained classes have core containing $a$, and similarly at $b$.
If there were no common class, delete both points and discard
$2+e_a+e_b$ retained classes of these two kinds. On the remaining
ten points of weight $v$ this leaves $1+v$ retained classes, so
the repair lists must cover at least one site of **each** complementary
pair, counting demand across both sites.

Let $j\le3$ be the number of P pairs. Count just the complementary
pairs splitting each P pair, so none of these prescriptions helps.
There are
$$
                   2^{j-1}\binom{10-2j}{5-j}
                    =126,70,40,24
$$
such pairs for $j=0,1,2,3$. A short list costs at most 13 and Q
at most six. A triple meeting $u$ distinct P pairs once each and
otherwise outside them costs at most
$$
              2^{j-u}\binom{7-2j+u}{2-j+u}
$$
before its two outliers. This counts five-sets containing the triple
and splitting the pairs. Use zero for an invalid lower index.
A triple lost in deletion or containing a P pair costs only its
outliers. Thus each of the other $4-j$ lists costs at most
$23,17,13,13$ respectively. In every column the sum falls short.

Consequently every two points of $O$ lie together in some retained
core. At most two retained cores can have size at least two. Indeed
their classes each cost at least $330-120=210$ in shortfall from
a star, while total retained shortfall is at most
$$
 (3+w)330-792-330w+3\cdot120+38=596.
$$
Here three P lists and one T give the largest repair allowance.
Two proper subsets of $O$ cannot cover all pairs in $O$, proving
the claim.

## Finishing the matching

We use induction on the number of S lists. A Q list has at most
four retained entries on any matching. We use the mixed table
above and the [three-triple row](Opposite-Repairs.md#three-simultaneous-traces)
allowing one four-set beside three triples and seven individual sites.

With at least two Q lists the matching always works. If one of the
other two lists is short or also Q, allow it thirteen entries. Beside
the two Q lists one can pay for 26 sites, a pair and thirteen sites,
or a triple and fifteen sites, by the mixed table. Otherwise hit the
other two prescriptions by equal or disjoint edges, and hit one Q
as well. An unhit four-set still has at least two free points. The
remaining Q and at most four outliers cost at most eight.

Suppose an S occurs. If $|O|\ge2$, exchange it for the retained
class just found. A new P pair is disjoint from every old P pair.
This reduces the number of S lists. Otherwise
$|\bigcup_i K_i|\ge11$.

* Without Q this forces disjoint cores of sizes $2,3,3,3$. Hit them.
* With one Q count the S and P lists among the other three. If there
  are three, their cores and the Q core must be disjoint with sizes
  $2,2,2,5$. Hit them. If there are two and Q has size-four core,
  the same reasoning gives $2,2,3,4$. If instead Q is a singleton,
  the mixed table suffices for a triple and 29 sites or for a pair,
  a triple and 16 sites.
* With one S and two T beside Q, a singleton Q costs one extra site
  for a total of at most 18 beside two triples. For size-four core Q,
  at least one T has core size three, hence is exact. Now we have at
  most 15 sites beside two triples and a four-set. Both cases fit
  the table.

Finally assume no S. With a single Q and three T, the three-triple
row applies. In the other single-Q cases hit all three P and T
prescriptions if possible. Q and at most four outliers cost at most
eight. If the three prescriptions cannot all be hit, their union
has size at most five. Indeed two prescriptions always admit equal
or disjoint edges. If two together have fewer than four points,
they share an edge and the third can obstruct only when the union
has size below six. Otherwise a union of size at least six gives
two representatives per set by Hall's theorem.

Hence there are two points outside these three prescriptions and
the Q core. By the retained-class result a retained core contains
both. Exchange a P list for this class, using those two points
as its pair. The other two prescriptions admit equal or disjoint
edges avoiding the new pair. This finishes the single-Q cases.

With four P or T prescriptions, if all can be hit the outliers
cost at most eight. Otherwise their union has at most eight points.
Indeed if a pair of prescriptions has union of size below four,
use a common edge. A total union of size at least nine then forces
the two remaining prescriptions to be disjoint triples avoiding
the first union. With all two-set unions of size at least four,
a failure of Hall for two representatives per set would require
three prescriptions on at most five points, or four on at most
seven. This proves the bound. Four P pairs alone are disjoint,
so the retained-class result applies and yields a core of size
at least four. Exchange one list for this Q and use the single-Q
case. This proves the theorem.

## Consequences for short lists and centers

Even without any prescriptions, **any four nonempty restrictions on
the same twelve points include one of size at least 21**.
Suppose otherwise. The four cores cover the ground. Indeed a point
outside their union could be deleted leaving four nonempty lists
of total size at most 80 on eleven, contrary to
[85 losses](Lower-Cores.md#theorem).

Write $a\le b\le c\le d$ for the core sizes, with sum at least
twelve. Each of the following matching arguments needs only that
these four lists retain at most nine entries together on one
matching. We can take any $p$ of them for repairs, where
$1\le p\le4$ as above.

* For $b\le1$ there must be two singleton lists, leaving at most
  42 sites altogether, below [44](Matching-44.md).
* For $b=2$, either the cores are disjoint and $a=2$, or
  $c\ge4$ and $d=5$. Indeed when $a=1$ the latter sizes are
  already necessary. In the first case hit all the cores. In
  the second use a pair, a four-set and 21 sites.
* For $b\ge3$ and $c\ge4$ use a triple, two four-sets and 20
  sites. For $b=c=3$ and $d=5$ use two triples and 21 sites.
  The remaining cases have $a\ge2$. With $a=2$ the four cores
  are disjoint. Otherwise hit the first three triples and allow
  four entries for the fourth core when its size is four. When
  all sizes are three the cores are disjoint.

Here we used the [mixed table](mixed-lists.md#theorem) again.

For a center assignment, say a class is available at $x$ if,
on every twelve-set avoiding $x$, it has at most thirteen members
or all but at most two of its members contain a common triple.
The alternative and triple may depend on the twelve-set.
Assign any available classes at such centers and let $c_x$ count
the assignments. Then
$$
                     \sum_x(c_x-e_x)_+\le3
$$
provided at least four points have weight zero. Indeed reserve up to $e_x$
classes per point. Given four excess classes delete their centers,
padding with ordinary points, and use these four and the reservations
there in the theorem.

In particular **at least four classes** in a minimum-mass first
failure are unavailable everywhere, since the palette has $7+W$
classes and $W\le8$. The same holds with assignments chosen in
stages. After fixing any subset of the unreserved assignments,
project away their centers. Every further assignment may use
availability tested just on the projection, provided all the fixed
centers are among the four used in the deletion. This follows by
exactly the same choice of repair lists.

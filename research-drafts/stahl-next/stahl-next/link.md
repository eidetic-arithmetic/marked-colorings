# A fixed link and a shrinking ground

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

The last rank-five residue reduces to **fold 26** at orders
$14$ through $36$. It suffices to prove
$$
                      \chi_{26}(KG(n,5))=6n-8
$$
at these orders. At a minimum-mass first failure every mark is
at most five. This strengthens the [fold-31 reduction](heavy.md#theorem).

We use two collections of five-sets at once. Keep the entire link
at a fixed point $x$ even as the ground for the other sets shrinks.
A color with many members on that smaller ground forfeits many
members of the original link. This permits further deletions with
a bound on the cost on **both** collections.

Use the notation and normalization of [the heavy mark proof](heavy.md#theorem).
Suppose $h=e_x=6$, put $q=W-6$ in this proof only and write
$b=n-9+W$. We have $0\le q\le10$ and $q\ge2$ at fourteen.
The demands on all sites and on the link at $x$ are respectively
$$
 D=\binom n5+WA,\qquad D_x=7A+qB,\qquad
 A=\binom{n-1}4,\quad B=\binom{n-2}3 .
$$
All classes are maximal nonstars. Run `python3 -B link.py` for the
integer calculations including the prerequisites from [heavy.py](heavy.py).

## Keeping the number of exceptions in the price table

Write $M=n-4$ and $K=K_n=A-\binom M4+\binom M2$ for the triangle
size. Call classes of size greater than $K$ large. Choose a point
of maximum degree as the center. Use the following counts.

* $j$ classes have size at most $K$.
* $u$ are Hilton–Milner classes, each with one exception.
  None has center $x$ by [single-exception repair](repair.md#one-exception).
* $p$ other large classes have center $x$ and $r$ other large classes
  have center different from $x$.

For a large class the diversity $g$ is at most $M$ by
[the shadow bound](heavy.md#two-four-sets-suffice-above-triangle-size).
The same calculation applies at fourteen. Let $t$ be the size of
the intersection of the exceptions. The routine `types` uses
these upper bounds, discarding rows of size at most $K$.

1. For $g=2$ use $T_t$, where $1\le t\le4$. This also follows
   by counting the four-sets disjoint from at least one exception.
2. For $t=4$ use $A-\binom{M-1}4+\binom{M-1-g}{4-g}+g$.
   A member through the center avoiding the common trace must
   contain all $g$ extensions. A binomial with negative lower
   index is zero.
3. For $g\ge3$ and $t<3$, [the prefix calculation](heavy.md#two-four-sets-suffice-above-triangle-size)
   gives only $g=3,t=2$ at fourteen or fifteen, of sizes at most
   $A-157,A-270$, respectively. The same prefix test now runs at
   fourteen too. For $t=3$ the [graph test](heavy.py) there allows
   the additional case of three tail edges with no two-vertex cover.
   The four-set cover count plus three is at most $\binom{10}2+2$,
   giving size at most $A-163$.
4. Otherwise for $t=3$ remove the common triple from the exceptions
   and fix a pair meeting every resulting edge. Let $a,b$ count
   the neighbors of its ends outside the pair, $k$ their common
   neighbors, $v=a+b-k$ and $e$ the indicator of the pair itself.
   Both counts are positive since the tails have no common point.
   Here $g=a+b+e$. The number of four-sets meeting every edge is
   $$
   P=\binom{M-2}2+\binom{M-2-a}{3-a}+\binom{M-2-b}{3-b}
       +(1-e)\binom{M-2-v}{4-v}.
   $$
   Split by including both ends, either end alone, or neither.
   The size bound is $A-\binom M4+P+g$. The graph contains a
   triangle exactly when $ek>0$.

## Repair at weight six

For a class centered at $x$, $t=4$ is possible only if another
weight ties $h$. From fifteen points onwards the two-trace
proof gives a further test. Given two covering four-sets $R,R'$
for the exceptions, use all common colors at $R+x,R'+x$.
If any still unserved exceptions remain, each is tight and
[the common palette bound](heavy.md#repair-with-two-four-sets) gives
$$
 e(E\setminus(R\cap R'))\ge h-7+|R\cap R'|                    \tag{1}
$$
when the outside has size at least ten. At fifteen and sixteen
we can instead rule out the class if $h>n-11+q$, since $q\le5$
in that case and the outside has size at least five.

If the remaining exceptions contain one common quadruple, process
the colors there with $x$ adjoined. Previously processed colors
already serve every remaining exception. Hence the
[one-trace proof](repair.md#exceptions-through-a-common-trace) still
applies. In particular this finishes the deletion if $q<h$.

* With two exceptions choose a four-set in each retaining their
  intersection. Both must survive if $q<h$, so their disjoint
  tails require $q\ge2(t-1)$ by (1). This bound is automatic if
  $q\ge h$. For $t\le2$ at the small orders where the outside
  might have fewer than ten points, the second bound above implies
  the same test whenever needed. Explicitly $t=1$ costs zero and
  $t=2$ only needs $q\ge2$. At fifteen the second bound forces
  this. At sixteen it forces $q\ge1$ and for $q=1$ the proof gives
  $e(E\setminus(R\cap R'))\ge h+11-n=1$ separately on both tails.
* For $t=3$, use the two covering four-sets sharing the triple.
  Each surviving tail has weight at least two. At fifteen use the
  second bound on the common palette, which gives the same two.
  If $q<3$ the tails all contain the same point or none survive.
  For $q=3$ they intersect pairwise. To avoid a common point they
  must contain a triangle. This condition concerns the full tail
  graph even when some of its edges have already been repaired.

These tests are in `at_six`. At fourteen only the tie test is used.

## Budgets before restriction

The upper limit on $u$ comes from [removing HM centers](heavy.md#counting-on-two-different-grounds).
If $q\le4$, or if there is a tie with $2+q-6\le5$, there are at
most five marked points. All HM centers are ordinary. Otherwise
allow $q$ extra HM classes to pay for all the weights off $x$.
Let $s=n-12$ in the first case and $s=n-12+q$ in the second.
If $s\le16$, $s$ HM classes would give a saving with at most
sixteen losses at twelve. Indeed consume one mark for each such
class while its center has a mark, at most $q$ times since none is
centered at $x$. At least $n-12$ classes with now unmarked centers
remain. Use exactly $n-12$ of them to remove their centers, padding
with other unmarked points to reach twelve. This retains all marks
still present since $1+q\le11$. Each removed class costs at most
one exception. When $s>16$ the same argument with $s+1$ classes
at eleven points contradicts
[the seventy-loss bound](large-thirteen.md#at-least-five-classes-of-size-at-most-405).
Thus $u\le s-1$ or $u\le s$, respectively.

Let $X$ be the largest size allowed in the $p$ group, or $K$ if
the group is impossible. Require
$$
                 jK+pX+rT_4+uT_5\ge D.
$$
Using the listed pairs of allowances (exception count, size)
for the $p,r$ groups, add them one class at a time. Discard a
pair if both entries are at most the entries of another pair.
The routine `combine` thus retains all necessary possibilities.
Require their total size to be at least $D-jK-uT_5$. Let $E$ be
the largest corresponding exception count plus $u$. Similarly
let $E_p$ bound just the $p$ exception count using $rT_4$ for
the other size allowance. Require
$$
                 D-D_x\le jK+rT_4+uT_5+E_p.
$$

Replace all large classes by full stars at their centers. The
[sorted-center argument](large-thirteen.md#at-least-five-classes-of-size-at-most-405)
applies with total signed surplus $n-9-j$. It excludes $j\le1$
for $E<126$ and $j=2$ for $E<70$. For $j=3,E\le22$ use the same
eleven-point bound or the [random cycle at twelve](large-thirteen.md#at-least-five-classes-of-size-at-most-405).

## The price of an original link

Let $U$ consist of $m\ge10$ points off $x$. For an intersecting
family of size at most $K_n$, let $d$ count **all** members
through $x$, and $g$ count members inside $U$. The two counts
satisfy
$$
 0\le g\le\binom{m-1}4,\quad
 d\le f_m(g):=\min\{K_n-g,\ A-D_m(g)\},
$$
where, writing $S(g,k,l)$ for the Kruskal–Katona lower bound on
the $l$-shadow of $g$ distinct $k$-sets,
$$
 D_m(g)=\sum_{i=0}^4\binom{n-1-m}i S(g,m-5,4-i).
$$
The first bound is Erdős–Ko–Rado. For the last one choose $i$
points outside $U+x$ and $4-i$ points from the shadow of the
complements in $U$ of the $g$ members. Adjoining $x$ gives a
forbidden site. The location of the ground $U$ is arbitrary.

Suppose $j$ such classes each have $g\le c$. For any $v\ge u\ge0$
one has
$$
 u\sum d+v\sum g\le j\max_{0\le g\le c}\big(uf_m(g)+vg\big).       \tag{2}
$$
Use only $g$ up to the upper bounds above. In `prices` take the
upper convex hull of the points $(g,f_m(g))$ in increasing order,
popping the middle point of the last three whenever it is on or
below their chord. For each final segment from $(a,b)$ to $(s,t)$
use $(u,v)=(s-a,b-t)$. All points lie on or below each extended
segment by concavity of the hull. Since $f_m(0)=K_n$ and
$f_m(g)\le K_n-g$, all its slopes are at most $-1$.
Also use the unit price on both counts and the residual count
alone. The routine `fits` tests (2) with lower bounds $L,G$ in
place of the two sums, more generally whenever $uL+vG$ bounds
the combined bill from below for the tested prices.

## Two uses of the link price

Throughout let $L=D_x-pX-(u+r)B$ where now $u$ again counts HM
classes. This charges the full size allowance of each of the $p$
classes to the link. Each of the $u+r$ other large classes can
contribute at most $B$ through both its center and $x$.
Their contributions off their centers and all contributions of
the $p$ classes off $x$ come from at most $E$ exceptions. In every
application of (2) subtract **all** $E$ from the second demand.
Indeed an exception in the link costs no more than one on the
residual ground. The two collections are disjoint. The same rule
works when the adjusted second demand is negative.

**After removing the other centers.** Choose $m=n-1-u-r$ points
off $x$ avoiding these centers, using zero points if this is
negative. Require $jK\ge L+\binom m5-E$. For $m\ge10$ use
(2) on this ground with $G=\binom m5-E$. For $m\ge12$ the
following recursion strengthens the test.

First allow the full Erdős–Ko–Rado bound for $c$. If the test fails
we have a contradiction. Then try these successively smaller caps.

| $c$ on the current $m$ points | Exceptions $a$ on removing one class exceeding $c$ |
|---|---:|
| $T_5(m)$ | 0 |
| $T_4(m)$ | 1 |
| $K_m$ | $m-4$ |

Indeed a restriction exceeding the first cap must be star-contained.
For the second, complete to a maximal intersecting family on the
$m$ points. It is a star or HM by [the class bounds](five.md#normalization-and-capacities).
For the third row use the same diversity and shadow test as for
the original large classes, also checked at orders twelve through
fourteen. If (2) rules out the cap, there is a class exceeding it.
Its original link size is at most $f_m(c+1)$ by monotonicity.
Remove this class and its current center, passing to
$$
          (m-1,j-1,L-f_m(c+1),E+a).
$$
The new exceptions need cover losses only on the smaller ground.
The link is still measured on all $n$ points. The recursion
`residual_tests` needs just one successful choice of cap at each
step. If $c+1$ is above the possible range there is an immediate
contradiction.

**After removing only some HM centers.** For
$0\le k\le\min(u,n-11)$ choose $m=n-1-k$ points avoiding $x$ and
the centers of any $k$ HM classes. Pad the removals as needed.
If $q\le4$ all HM centers are ordinary and we may retain every
other mark. Use $a=q$ in this case and also for $k=0$, otherwise
use $a=0$. Write $S=\binom{m-1}4$. The remaining $u-k$ and $r$
classes contribute through their own centers at most
$$
 U_1=S-\binom{m-6}4,\qquad
 U_2=S-2\binom{m-6}4+\binom{m-7}4,
$$
respectively. For the first use the need to meet one exception
and for the second two distinct exceptions. Their traces on the
other $m-1$ points can be padded to distinct five-sets. The
intersection of two distinct five-sets has size at most four.
If the center is absent the bound still holds. Apply (2) with
$$
             G=\binom m5+aS-(u-k)U_1-rU_2-E.
$$

## The last two cases

The loop `profiles` leaves the following counts, both without a tie.

| $n$ | $q$ | $j$ | $p$ | $r$ | $u$ | $E$ | $L-E$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 17 | 2 | 3 | 6 | 5 | 2 | 34 | 3039 |
| 18 | 2 | 3 | 6 | 6 | 2 | 26 | 4166 |

In either case one of the three smaller classes has original link
size at least $(L-E)/3$. On **any** eleven points off $x$ this
class has at most 28 members since
$$
              3(A-D_{11}(29))<L-E.
$$
The values of $D_{11}(29)$ are 835 and 1166 respectively.

Replace all large classes by their stars and restrict away from $x$.
The $p=6$ centers at $x$ cancel its weight. On the other $n-1$
points the signed center counts minus weights sum to $n-12$.
The eleven smallest entries have sum at most zero. A positive sum
would require every other entry to be positive as well, exceeding
the total. Take those eleven points and drop the class just found.
The other two now face demand $1$ minus the signed counts on
each five-set, up to $E+28<70$ losses. If the eleventh entry
were positive, the first ten would have negative sum. Among
126 complementary pairs on them some pair is intact and requires
at least three incidences, impossible for two classes. Thus all
eleven entries are nonpositive. Even dropping their extra demands,
the [seventy-loss bound](large-thirteen.md#at-least-five-classes-of-size-at-most-405)
excludes this. Consequently $h\le5$, proving the theorem.

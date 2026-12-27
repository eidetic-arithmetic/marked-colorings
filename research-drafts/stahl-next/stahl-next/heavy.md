# A largest mark of at most six

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

If Stahl's formula fails at rank five, it fails at **fold 31** at
some order between 14 and 36. In particular it suffices to prove
$$
                 \chi_{31}(KG(n,5))=7n-8
                 \qquad (14\le n\le36).
$$
The individual [sufficient folds](five.txt) can be smaller.

By the [first-failure reduction](five.md#theorems), take the least
failing order $n$, then the least failing $q$ for fold $5q-4$.
There is a saving with $b=n-9+W$ names against $1+e(S)$ on
five-sets. Minimize $W$ among such savings with $0\le e_i\le q-1$.
The largest weight $h$ still equals $q-1$, since completing all
weights to $h$ by stars would give a saving at fold $5h+1$.
The proof below gives **$h\le6$**. Completing instead to six gives
the claimed test. No order beyond a smaller open one is assumed
settled.

As in [the capacity proof](five.md#normalization-and-capacities)
all classes can be taken maximal intersecting and none is a star.
Write $A=\binom{n-1}4$, $B=\binom{n-2}3$, $m=n-4$, and use the
bounds $T_0,\ldots,T_5$ there, increasing with the number of
transversal pairs in a pair star. A triangle has size
$$K=A-\binom m4+\binom m2\le T_3.$$
The [HM count](five.md#forcing-multiple-classes-outside-hiltonmilner)
and total capacity give $W\le16$ in this interval.
Suppose $h\ge7$ at $x$ and write $a=W-h$. At fourteen we may
take $a\ge2$ by the [two-mark price](two-fourteen.md#theorem).

## Repair with two four-sets

Fix a class $F$. Suppose every member missing $x$ contains one
of two four-sets $R,R'$ off $x$. Put $Y=R\cup R'\cup\{x\}$ and
$r=|R\cap R'|$. Then
$$
 h\le 7-r+a \quad\text{if } n-|Y|\ge10,\qquad
 h\le n-11+a \quad\text{if } n-|Y|\ge5\text{ and }a\le5.       \tag{1}
$$

Indeed take all colors common to $P(R+x)$ and $P(R'+x)$,
where $P$ denotes the full palette at a site. Each of these
other than $F$ can take every still missing exception. A member
of such a color off $x$ must meet both four-sets. Use
[ordered repair](repair.md#ordered-repair). By minimality of $W$
there must remain a tight exception $E$ containing every common
color in its palette. This includes $F$ if it was common.

On the complement of $Y$ at least $n-|Y|-8+e(Y^c)$ names are
needed in the first case, by minimality of the failing order and
completion to a uniform weight. In the second case one five-set
there contains all its positive marks, requiring $1+e(Y^c)$ names.
None of those names occurs at either site. Subtracting the available
union size from the sum of the two demands gives at least
$$
 h+3-|Y|+e(R\cap R')\quad\text{or}\quad
 h+12-n+e(R\cap R')
$$
common names, respectively. The upper bound $1+e(E)\le1+a$
gives (1). Keeping the actual $e(E)$ can give a stronger result.

With just one shared four-set the [original repair](repair.md#exceptions-through-a-common-trace)
already forces another point of weight at least $h$.
A single exception at $x$ is impossible even in a tie. It would
require six points of weight at least $h$, exceeding the mass bound.

## Two four-sets suffice above triangle size

Let $15\le n\le36$ and $|F|>K$. At a point of maximum degree
let $H$ be the exceptions and $g=|H|$.

* $g\le m$.
* For $g\ge4$ the exceptions share a triple. For $g=3$ the same
  holds except at $n=15$, where two exceptions sharing four points
  and one further exception are also allowed.
* If all exceptions share a triple, they can be covered by two
  four-sets containing that triple. Here covering means every
  exception **contains** one of the four-sets.

For the first assertion use
[Kupavskii–Zakharov at $u=3$](https://arxiv.org/pdf/1709.02829#page=1)
to exclude $g\ge\binom m2$. On the $n-1$ points off the center
count the four-sets disjoint from some exception. Their number $D$
satisfies
$$
 D<\binom m4-\binom m2+g.
$$
The Kruskal–Katona four-shadow bound for the $g$ complementary
$(n-6)$-sets excludes the remaining $g>m$. This uses
[the same binomial expansion](twelve.md#how-many-exceptions-can-be-afforded)
as at twelve points.

For the second assertion try prefixes of up to four distinct
pairwise intersecting exceptions. Fix the first. At each step
points with the same memberships in the prefix can be permuted
freely. Try one next set per vector of counts in these cells.
For each prefix compute $D$ by inclusion-exclusion and stop
if $D\ge\binom m4-\binom m2+m$. The surviving four-tuples
all share a triple. If an entire family with at least four
exceptions did not, three points of its first set would each
be missing from some exception. Together with the first these
give a violation on at most four sets, padded to four if necessary.
At length three also test the sharper bound with $g=3$ for
a completed family.

For the last assertion delete the common triple from the exceptions,
leaving a graph of $g$ edges on $m$ points. Let $P$ count the
four-sets meeting every edge. Then $P+g>\binom m2$. Suppose
no two vertices meet all edges. Start with two disjoint edges
since a pairwise intersecting graph is a star or triangle.
Only four candidate covers remain, selecting one endpoint of
each. Pick a candidate still meeting the prefix, and branch on
the next edge avoiding it. At most two new points are needed
per step and their labels can be chosen in order of appearance.
Stop if the current $P$ plus $m$ is at most $\binom m2$. If the
candidates run out before that, the prefix has just three
edges and $P+3\le\binom m2$. A fourth edge would be needed.
All its choices stop by the first test. This proves the assertion.

Run `python3 -B heavy.py` for these checks in `verify`, `prefixes`
and `graph`. The four-set count on $N$ points for a list $L$ of
sets to be met is
$\sum_{I\subseteq L}(-1)^{|I|}\binom{N-|\bigcup I|}4$.

## Classes concentrated at the heaviest mark

The following is a size bound $Z$ on a class centered at $x$.
Use the first applicable row.

| Condition | $Z$ |
|---|---|
| A second point has weight $h$ | $T_4$ |
| $n=14$ or $h\le4+a$ | $T_3$ |
| $n\ge16$ and $h\le5+a$ | $\max(K,T_2)$ |
| $n\ge17$ | $\max(K,T_1)$ |
| Otherwise | $K$ |

For the first two rows, a class with four or five leaves at another
center cannot have maximum degree at $x$. Indeed off that center
there are at most $n-5$ exceptions, and even a single forced pair
through that center gives at least $\binom{n-3}3$ members missing
$x$ if a leaf different from $x$ is used. At $x$ itself use the
single-trace conclusions above.

In the remaining rows it suffices to consider $|F|>K$. There is
no transversal pair missing the center since its forced members
off the center would outnumber $m$. The leaves at the center
are exactly the points common to all exceptions, by maximality.

In the third and fourth rows a common triple gives two four-sets
with $r\ge3$, impossible by (1) since $n\ge16$ and $h>4+a$.
For the fourth row, two common points would require $g=2$
by the classification. Choose a four-set in each exception
retaining the intersection, so $r\ge2$. Apply (1) since $n\ge17$
and $h>5+a$. In the last row $n=15,16$ and $h>n-11+a$.
Here $W\le16$ gives $a\le5$. In all cases two four-sets suffice,
including the exceptional three-member case at fifteen. Their
union with $x$ has size at most nine, so the second bound of (1)
excludes this row above $K$ as well.

## Counting on two different grounds

Call the $u$ Hilton–Milner classes and the $r$ other classes
exceeding $Z$ the classes to be removed. All have centers different
from $x$. Each HM class has one exception. The others have at
most $m$ by the classification, or at most $n-5$ by the four-leaf
description at fourteen. Put $j=b-u-r$. Total demand gives
$$
 jZ+rT_4+uT_5\ge\binom n5+WA.                              \tag{2}
$$
Now keep **all** sites containing $x$, together with all five-sets
off $x$ avoiding the $u+r$ chosen centers. A removed class can
contribute at most $B$ members through its center, and its entire
exception allowance **once** across the two groups of sites.
Thus
$$
 jZ+r(B+m)+u(B+1)\ge(h+1)A+aB+\binom{\max(0,n-1-u-r)}5.   \tag{3}
$$
Overlapping or repeated centers only leave more points.

For $n\le28$ and at most five marked points, $u\le n-13$.
All HM centers are ordinary by [single-exception repair](repair.md#one-exception).
Otherwise remove $n-12$ HM classes and their centers, discarding
additional points to reach twelve if needed. At most $3+W$ names
remain and one must keep the mark mass on these twelve points.
There is room to retain all marks because there are at most five.
This gives at most $n-12\le16$ losses, contradicting
[the twelve-point loss bound](cube-loss.md#theorem).
The support is at most five if $a\le4$, or in a tie since
$2+W-2h\le4$.

The loop in `capacity` verifies that (2) and (3) are incompatible
for all the resulting counts. The 714 cases count orders, masses,
largest weights and tie choices before the loops over $u,r$.
This proves the theorem.

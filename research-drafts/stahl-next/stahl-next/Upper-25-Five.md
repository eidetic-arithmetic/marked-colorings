# Four-extension choices are necessary at every remaining weight

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure on $17\le n\le25$ points take
maximal classes. Write $D$ for the number of deficient four-sets
with no five-extension choice. Each such four-set has an additional
class with [exactly four extensions](Upper-25-Deficient.md#theorem).
The following lower bounds cover all remaining weights.

| Weight | $D$ at least | Proof |
|---:|---:|---|
| 5 | 6 | Below |
| 6 | 1 | [Center multiplicities](Upper-25-Six.md#theorem) |
| 7 | 1 | [Excess through two marks](Upper-25-Seven.md#theorem) |
| 8 | 5 | [Rank splitting](Upper-25-Balance.md#theorem) |
| 9 | 31 | [Rank splitting](Upper-25-Balance.md#theorem) |
| 10 | 39 | [Rank splitting](Upper-25-Balance.md#theorem) |

At weight five at least **two** such four-sets have no four-extension
choice in any class of the following kinds.

* The class has at least four transversal pairs or a triangle of them.
* Some point $x$ has the property that no four-set has three distinct
  extensions in the class missing $x$. This includes every class with
  at most two exceptions at a point.

We prove both weight-five assertions. Here we have five unit marks
and $n\le23$ by [the joint rainbow bound](Rainbow-Joint.md#order-24-with-five-units).

## Two conflict counts

In each class take all transversal four-sets and all four-sets having
exactly five extensions. In the second count include also four-sets
having exactly four extensions in classes of the two displayed kinds.
In either case let $d$ be the minimum deletions to make the records
intersecting. If $k$ deficient four-sets have no additional choice
among these records, [the rank-four loss bound](Upper-25-Mass.md#pricing-the-original-conflicts-on-a-smaller-ground)
gives $\sum d\ge126-k$.

Every record meets every transversal pair, as avoiding the pair would
allow at most two extensions. A triangle forces intersection, and so
do five pairs at a center since then every record contains the center.
In the second displayed kind every record contains $x$, again giving
$d=0$. With four pairs at a center every record missing that center
is the same four-set, so $d\le1$. In the first count a four-pair
class with $d=1$ has [at most four exceptions](Upper-25-Six.md#a-four-pair-class-with-a-conflict).
In particular for a class having at most three pairs, if $d>0$
we can use the original five-extension bounds in both counts.

## Three retained pairs

For classes with at most three original pairs, start with
[the capacity from weight seven](Upper-25-Seven.md#sharper-size-bounds)
for a restriction to $m$ points, keeping the original $d$. Let $t$
count original transversal pairs retained. Write $T_i$ for the
[usual bounds](retained-five.md#theorem).

When $1\le d\le5$ use $T_2(m)$ for $t\le2$. With $t=3$ we have a
center $x$ with leaf triple $Q$. Every exception contains $Q$ and
a further edge. A disjoint pair of records has the form $x+A,Q+v$
with $|A|=3$. Each record has a
[unique disjoint member](Upper-25-Exterior.md#the-rank-bound).
Thus all but one member through $x$ missing $Q$ contain $v$.
Some original exception misses $v$, since otherwise the original
class has a fourth pair. A member through $x,v$ missing $Q$ must
meet the further edge of this exception. This accounts for at most
$\binom{m-5}3-\binom{m-7}3$ members, even if $v$ or some points of
the edge are lost. Also all but at most one of the retained exception
edges meet $A$. There are at most $3(m-4)-6$ edges meeting a given
triple on $m-4$ points. Thus for $t=3$ charge at most
$$
 \binom{m-1}4-\binom{m-4}4+1+
 \binom{m-5}3-\binom{m-7}3+3(m-4)-5 .
$$

## Cross-intersection for one retained pair

For $6\le d\le35$ we have $t\le2$. Use the
[rounded no-pair bound](Upper-25-Seven.md#sharper-size-bounds)
together with $T_0(m)$ at $t=0$ and the
[two-part bound](Upper-25-Mass.md#pricing-the-original-conflicts-on-a-smaller-ground)
at $t=2$, possible only for $d\le15$.

At $t=1$ consider the two families of four-sets accompanying
exactly one endpoint of the retained pair. They are cross-intersecting
on $N=m-2$ points, with sizes $f\ge g$ after interchanging. Use
[the rank split](Upper-25-Balance.md#two-uses-of-the-split) in
dimension seven, maximized over $6\le d\le35$, for the size of
each family. As there, all point degrees are at most
$\binom{N-1}3-\binom{N-5}3$.

For any upper bounds $a,b$ on the maximum degrees, starting with
the stated bound capped by the respective family sizes, decrease
$a$ to at most
$$
                    \binom{N-1}3-K(g-b,N-5,3).
$$
Indeed at each point $y$ at least $g-b$ members of the second family
miss $y$. Their complements on the other $N-1$ points forbid their
whole triple shadow in the first link. Use the Kruskal–Katona
minimum shadow $K$. Decrease $b$ symmetrically using $f-a$.
Iterate to stability or reject when $Na<4f$ or $Nb<4g$.

Maximize $f+g$ by this test, adding $\binom{m-2}3$ members through
both endpoints. For example at $m=17$ the resulting bound is 1039.
The replay searches only pairs improving the current upper estimate
for the maximum among pairs already tested, initialized by the
single-family bound to allow $g=0$.

## Final restriction

Take the minimum of the starting capacity and the maximum of the
applicable new bounds. As in the [deletion recurrence](Upper-25-Mass.md#removing-ordinary-centers),
let $D_m(j,s)$ maximize total capacity of $j$ such classes with
deletion sum $s$. The capacities are nonincreasing in $d$, as checked
in the replay.

There are $n-4$ classes. Let $j$ of them have at most three pairs.
All others have ordinary centers, by
[the five-mark exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
and [one-exception repair](repair.md#one-exception). Let $c$ of these
others have $d=1$. Drop $n-m$ of these other classes and their
centers, padding with ordinary points to retain
$m=\max(12,j+4)$ points. Prefer the $c$ classes. All dropped classes
have at most $m-4$ surviving exceptions each. In the first count
use at most four for each of the $z=\min(c,n-m)$ dropped classes
with $d=1$. Set $z=0$ in the second count. We require
$$
 D_m(j,126-k-c)+(m-4-j)T_5(m)+4z+(n-m-z)(m-4)
                  -\binom m5-5\binom{m-1}4\ge0 .
$$
Here $T_5$ is valid on a restriction by the
[nonstar completion argument](retained-five.md#a-restriction-bound-in-every-rank).

Run `leancap-run python3 -B upper25_five.py` for the
[replay](upper25_five.py). The largest left sides over
$0\le j\le n-4$, $0\le c\le n-4-j$ are as follows, taking the
largest permitted $k$ for each contradiction.

| Count | 17 | 18 | 19 | 20 | 21 | 22 | 23 |
|---|---:|---:|---:|---:|---:|---:|---:|
| First, $k\le5$ | -86 | -78 | -70 | -61 | -47 | -33 | -2 |
| Second, $k\le1$ | -81 | -72 | -61 | -49 | -41 | -31 | -9 |

Both comparisons are impossible.

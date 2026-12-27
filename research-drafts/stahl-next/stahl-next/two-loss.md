# At most one mark unit suffices

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

If a palette of $n-7+W$ intersecting four-families on $n\ge8$
points has loss at most 26 at demand $1+e(S)$, where $W=\sum e_i$,
there is one with no larger loss on **12 to 20 points and with
zero or one mark**. One may require the new point weights to fit
below the input under an injection. The reduction also holds when
the smaller-trace constraints are imposed on both palettes.

In particular, to prove the universal lower bound 27 it suffices
to prove it without marks and with a single unit mark. At the
latter mass the [retained order](Marked-Radius-Audit.md#retained-profiles-with-at-most-29-losses)
is at most 13. At mass zero it is [at most 15](pair-layers.md#result).

## Budget on the restriction

Use the [same minimality convention](three-loss.md#theorem). By
the earlier reduction only mass two needs exclusion. The original
order is $12\le n\le18$ by the
[original order calculation](Marked-Radius-Audit.md#original-and-retained-orders).
Remove the $o$ ordinary Hilton–Milner centers and their classes.
At most [three exceptions](center-loss.md#restricting-the-other-classes)
survive, so the loss on the remaining ground is at most 29.
The [extended layer test](Marked-Radius-Audit.md#retained-profiles-with-at-most-29-losses)
gives $10\le m=n-o\le13$, with a marked Hilton–Milner class at 13.

On this ground $U$ there are $j$ marked Hilton–Milner colors with
distinct centers and intact exceptions, and $k=m-5-j$ regular
colors. Set $A=\binom{m-1}3$, $M=A-\binom{m-5}3+1$ and
$K=3\binom{m-3}2+m-3$. For compatibility with the earlier
checks, allow $42-m\ge29$ losses. Thus the sum of the shortfalls
of the regular restrictions from $K$ and all memberships above demand
is at most $s=kK+jM-\binom m4-2A+42-m$.

| $m$ | $j=0$ | $j=1$ | $j=2$ |
|---|---|---|---|
| 9 | −1 | 1 | 3 |
| 10 | 4 | 9 | 14 |
| 11 | 13 | 22 | 31 |
| 12 | 24 | 38 | 52 |
| 13 | 34 | 54 | 74 |

The entry at $m=13,j=0$ is excluded by the layer bound. Put the
marks first and the $j$ centers at the first $j$ marks. Generate
the exceptions by the [same symmetries and palette test](three-loss.md#counting-unavoidable-overlap)
as for three units. There are two weight choices for $j=0$ and
three configurations for $j=1$. For $j=2$ there are nine at $m=9$
and ten at each larger order. The [generator](two_cases.py) uses
the [five-point blocks](three-loss.md#what-a-pair-inside-five-points-forces)
$X_i=E_i+x_i$ made of each marked exception and its center.
At every four-set $S$ cap the demand by $1+e(E_i)$ for all blocks
containing $S$. Actual excess is unchanged by palette inclusion.
Subtract the $j$ known colors, clipping subsequent payments at
zero. At least $kK-s$ further useful payments are necessary.

## All retained transversal pairs

This test handles $m\ge11$ and also $m=10,j=0$. For each regular
class take its original transversal pairs inside $U$. Generate
the empty graph, stars with one to three leaves, and triangles.
For type $t$ use the [retained capacity](retained-pairs.md#theorem)
$C_t$, and require every extension of every pair. If any pair lies
in $X_i$ also require $E_i$ and check it meets every pair. Write
$Q$ for the union of the required members. Discard $|Q|>C_t$.
Every $E_i$ required in this way must have a unit left to pay it,
by the original upper bound on its multiplicity.

Charge $K-C_t$ plus the number of members of $Q$ with no remaining
unit. These prices are nondecreasing as other classes are placed.
If the current budget is $b$ with $l$ classes left, some next
price is at most $\lfloor b/l\rfloor$. Branch on all such choices,
and retain for later positions all choices costing at most $b$.
Use the [center limits](pair-layers.md#center-counts) on the
three-edge stars, counting the marked centers already placed.
The exception bounds remain strict since $3(18-4)=42<44$. Allow
repetitions, including arbitrary reuse of triangle vertices.
In consecutive runs of ordinary labels
still interchangeable, put a center first, then leaves or triangle
vertices, then unused points. Break the runs by these roles. For a
single pair use its smaller endpoint as center.

| $m$ | Cases | Prefixes with one class left | Complete lists |
|---|---|---|---|
| 10 | 2 | 5,300 | 0 |
| 11 | 15 | 43,113 | 389 |
| 12 | 15 | 1,312 | 0 |
| 13 | 13 | 36 | 0 |

### Competing for the remaining sites

For each complete list, let $b$ be its remaining budget. Class $i$
has allowance $p_i=C_{t_i}-|Q_i|$ for additional members. Across
all classes we still need $\sum p_i-b$ useful additions. Retain as
options for $i$ only unpaid or partially paid sites outside $Q_i$
meeting **every** member of $Q_i$. Seek the smallest $d_i\ge0$ such
that $p_i-d_i$ of its options can form an intersecting set. This
is a vertex-cover test on the disjointness graph, with budget the
number of options minus $p_i-d_i$. Fail if the sum of the $d_i$
exceeds $b$.

On the 32 lists passing this test, form one graph on pairs $(i,S)$
of class and option, omitting classes with $p_i=0$. Join disjoint
sites of the same class. Also join choices in different classes
at the same site if it needs only one more payment. Any useful
allocation can be represented by an independent set, choosing
just the memberships counted as paid. Relax the individual class
limits and ignore competitions for sites needing more than one.
Even then no independent set has size $\sum p_i-b$.

For both graph tests [two_forced.cpp](two_forced.cpp) first bounds
the vertex cover from below by a greedy matching. At maximum
degree at most one this is exact. Otherwise branch on including
a maximum-degree vertex or including all its neighbors instead.

## Large completions on nine and ten

The remaining cases have $m\le10$ and $j>0$. Complete each regular
restriction independently to a maximal family of diversity at least
two by the [restriction lemma](nonstar-ten.md#restriction-while-preserving-diversity).
Each addition reduces the shortfall by one and increases excess
by at most one even under the reduced caps. Hence the completed
classes still make at least $kK-s$ useful payments.

Choose the next class of greatest gain on sites with positive
remaining demand. Break ties by most such sites without marks.
With $l$ classes left the required gain is at least the ceiling of
the outstanding target divided by $l$. If $l\ge2$ this is at least
$K-\lfloor s/2\rfloor$, hence at least 50 and 63 respectively. At
nine with $j=1$ even the last class must gain at least 50.
The [closed-link enumeration](eleven.md#all-large-nonstars) at the
two thresholds gives six and seventeen types. The thresholds exceed
the zero-pair bounds 48 and 61.

[The search](two_small.cpp) uses [transposition cells](eleven.md#placing-two-families),
refining the target cells by the marks, exceptions and all preceding
classes. It enforces the earlier maximal gains and their tie breaks.
In a partial placement use the [point and pair counts](one-eleven.md#bounds-during-placement)
to bound unavoidable waste in the three disjoint regions containing
one or both specified points. At the last class the same vertex-cover
test on remaining sites suffices except at $m=9,j=1$, where we
enumerate it as well. The 7,946 last-color tests at nine and
106,611 at ten all fail. Seven complete lists remain at $m=9,j=1$.

## Returning the ordinary centers

The following earlier nine-point test is redundant. Its budget
assumes $n\le16$. In this paragraph only let $a$ count deleted
classes with exception outside $U$. Loss on $U$ is at most
$26+o-a\le42-m-a$, so $a$ also counts against $s$.

Here $s=1$, so the actual restrictions differ from the chosen
completions by at most one added member in total, and $a\le1$.
The demand on $U$ is $126+112=238$. The four remaining colors supply
at most $53+3\cdot51=206$, leaving at least 32 losses. Thus at
least six removed classes have their exception inside $U$.

For an ordinary center $y$ with exception $B\subset U$, every
$y+T$ for a triple $T\subset U\setminus B$ must have its full
$1+e(T)$ payments, since [all losses avoid $y$](center-loss.md#a-forced-loss-at-each-neighbor).
Its own class is absent. Another removed class could help only by
using that very set as its exception, costing one of the $a$ exterior
exceptions. Since these sites are distinct for different $y$, at
least five centers must have all these payments from the four
remaining classes alone.

To help at $y+T$, an actual remaining class must have all its members
inside $U$ meeting $T$. Count a completed regular class as available
if at most one member misses $T$, and the marked Hilton–Milner class
if $T$ contains its center and meets its exception. This is an upper
bound on the number available. Call $B$ good if the count is at least
$1+e(T)$ for every triple outside it. At most $1+e(B)$ removed
classes can use $B$, by the original multiplicity bound for each
exception. The seven lists all have
$$
 \sum_{B\ {\rm good}}(1+e(B)) < 5 .
$$
This final contradiction proves the theorem.

Run `leancap-run bash replay-two.sh` from this directory after the
[layer calculation](pair-layers.md#the-remaining-marked-graphs).

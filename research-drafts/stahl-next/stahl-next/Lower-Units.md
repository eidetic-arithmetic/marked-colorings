# Only unit marks at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at sixteen the weights are **five,
six or seven units**. In particular if sixteen fails at any fold
in the remaining residue, it fails at fold six, with at most
$23$ names instead of $24$. Indeed complete the unit weights
to all sixteen points with stars. This is a test at sixteen only.

With seven units at least one maximal class is Hilton–Milner
at a marked center, so there is a six-mark block. There are at
most eight classes of size at most 936. With five or six units
there are at most eleven or ten such classes respectively.

Use maximal classes throughout. By [the weight reduction](one-double.md#theorem)
and [mass eight](Lower-Mass-Eight.md#theorem), only $(W,z)=(6,5)$
and $(7,6)$ still allow a double, where $z$ counts positive points.

## Short lists in the selection argument

Use $j$ small classes of size at most 936 and $L=7+W-j$ large
classes. Assign the latter at maximum degree, reserving up to the
weight at each point, HM first. Write $r$ for the number in excess
and $b=j+r-7$ for the unpaid mass. By [the unpaid unit](Lower-Paid.md#theorem)
we have $j\ge5$, $r\le3$ and $b\ge1$.

On the original ground one can use **854** as the eligibility
threshold in the [simultaneous choice theorem](trace-audit/Trace-Audit.tex),
Sections 5–6. At this size the [center test](Lower-Paid.md#two-more-size-tests)
gives a pure triangle P, a fixed triple T with two outliers or
a fixed center with at most thirteen exceptions S. To run selection,
record an arbitrary dummy triple for S, treating its center as
fixed. Ignore the dummy prescriptions afterwards, keeping the
thirteen sites even if the dummy was destroyed. The payment
calculation only uses centers. All live P and T traces in any
selected subcollection of at most four admit a simultaneous hit
except for fixed-only cases, which need no orientation. In the
five-choice test this follows by passing to subcollections after
any additional center deletions. Only the remaining P and T
prescriptions need edges.

Here is the justification for keeping S. After exchanges at most
four positive restrictions remain by [the core bound](Lower-Cores.md#theorem).
Each large list is itself S. With four positives use the
[stronger four-list conclusion](Lower-Four-Lists.md#theorem),
which allows pairs meeting triples. With at most three positives
use [the mixed table](mixed-lists.md#theorem). Three S cost 39,
one P or T with two S costs 26 or 28 beside the prescription,
and PP, PT or TT with one S cost 13, 15 or 17. Three live
prescriptions can all be hit, leaving at most six entries. Three
fixed triples always admit this hit. In all these applications
distinct P pairs are disjoint by their witnessing edges. If a
pair occurs twice, prescribe it just once. Even with four lists
there are at most two others, so the same three-list bounds
apply, with zero cost for the duplicate on the chosen pool.

Thus for $j=6,7,8$ respectively at least $4,3,2$ classes have
size at most 853, using the last claim only for $r\ge1$.
The corresponding statement on projecting away any $i=1,2,3$
distinct surplus centers holds with caps $671,516,389$ by
the same selection theorem. For $j=5$ use four failures on
these projections, by the two-choice row. No projection is
used when $r=0$.

## Original and projected bills

Let $k$ be the number of distinct marked HM centers. These are
units by [repair](repair.md#one-exception). At $z=5$ there are
none, and for $z=6,7$ we have $k\le z-5$ and at most three
marked HM copies by [the copy bound](marked-copies.md#result).
Let $u$ count all HM classes.

Two excess HM classes cannot share a center. Delete that point
and these two classes, with one reserved HM companion if marked.
At fifteen points the remaining charge budget is at most
$5\cdot1001-3003+3=2005$, allowing all three exceptions.
The small classes and surviving large classes already cost
at least $270j+125(L-3)$, which is at least 2100 for $W=7$.
For $W=5,6$ there are at most $z-5+3\le W-2$ HM classes
including excesses. Thus at least $9-j$ non-HM large classes
survive, adding at least $55(9-j)$ to the bound, which now
reaches at least 2070 even at $W=j=5$.
Thus write $u=k+h+a$ with $h$ repeated marked centers and $a$
ordinary HM centers, where $h\le\min(k,3-k)$ and $a+h\le r$.

Let $d$ count large non-HM classes with fewer than four common
points among their exceptions. We use only lower bounds on $d$.

* With a double, $d\ge2-b$, since no HM or four-leaf class
  can be assigned at the double by [common-trace repair](repair.md#exceptions-through-a-common-trace).
* At $z=5$ all $L-r$ reserved classes count toward $d$ by the
  [unit exclusion](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark)
  and the same double argument.
* At $z=6$ with $k>0$, at most two reservations are outside $d$
  by [moving the center](moving-hm.md#theorem). Thus $d\ge L-r-2$.

Project away the first $i$ excess HM centers, taking ordinary ones
first, for every $0\le i\le a+h$. Put $c=(i-a)_+$ and $m=16-i$.
Drop those $i$ classes and the $c$ paid HM companions. There are
at most $i+c$ missing incidences. Use the [charge bounds](Lower-Five.md#charging-subsets-of-the-three-centers)
and [small-class projections](projection.md#theorem).

| $m$ | 16 | 15 | 14 | 13 |
|---|---:|---:|---:|---:|
| Small $J$ |429|270|157|82|
| HM $H$ |209|125|69|34|
| Four leaves $B$ |292|180|103|53|
| Other large $D$ |348|215|123|63|

The remaining room is at most
$$
 (m-9)\binom{m-1}4-\binom m5+i+c
 -jJ-(u-i-c)H-(L-u-d)B-dD.
$$
When $k=2$ and $c>0$ subtract another $1+\binom{m-6}3$.
Indeed at seven marks the two centers belong to the same
[block](marked-copies.md#blocks-and-multiplicities), since
distinct blocks would have identical sets of five leaves. The
other center survives and [loses a leaf](paid-centers.md#charges-on-any-smaller-ground).

On a proper projection each required failure above costs
$60,42,24$ on $15,14,13$ respectively. On the original ground
one class always costs at least 137 extra by the
[799 bound](Lower-Eight-Hundred.md#theorem). Each further required
failure at 854 costs at least 83. For $j=5$ charge 468 extra.
Indeed four failures at 840 cost 388, and either two classes cost
40 more each, or one does and at least four large lists are long
by the [five-class obstruction](Lower-Mass-Eight.md#a-general-five-class-obstruction).
Those four each cost at least 27 beyond their own original row,
even when already counted in $d$.

## Exhaustion

Run `python3 -B lower16_unit_profiles.py`. The [checker](lower16_unit_profiles.py)
takes every $5\le j\le7+W$, $0\le r\le\min(3,L)$ with
$1\le b\le W$, and every $k,h,a$ above with $u\le L$.
Use the least allowed nonnegative $d$ since $D>B$.
Discard if $d>L-u$. Minimize the remaining margin across all
the indicated projections including the original. Its maximum
by $j$ is as follows.

| $(W,z)$ |5|6|7|8|9|10|11|12|13|14|
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $(6,5)$ |−21|−41|−39|−37|−1|−56|−152|−307|−527| |
| $(7,6)$ |−61|−109|−106|−101|−43|−133|−296|−516|−736|−956|
| $(5,5)$ |306|307|309|311|313|176|39|−98| | |
| $(6,6)$ |238|183|180|185|187|50|−87|−307|−527| |
| $(7,7)$ |125|57|5|32|−22|−120|−296|−516|−736|−956|

The double rows fail throughout. The seven-unit run prints
every nonnegative tuple. Each has $k\ge1$. The surviving tuples
are necessary conditions only.

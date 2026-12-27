# Two pairs of unit centers with the same four other points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass saving at $n\ge16$ with eight positive points,
if four distinct unit marks are centers of Hilton–Milner classes,
**all four classes have the same six-point block**. Here the
block consists of the center and its unique exception. In particular,
at most one of the four centers can have a repeated class, and
the total number there is at most five in a first failure.

The blocks contain only positive points by [repair](repair.md#one-exception).
If a center lies in a second block, the blocks agree by
[exchange at equal weights](thin-three.md#six-point-blocks-of-unit-centers).
Each block can omit just two positive points. Thus the only
alternative is a split into two groups of two. Write $A,B$ for
the two pairs of centers, $T$ for the remaining four positive
points. The two blocks are $T\cup A,T\cup B$. We rule out this
split for arbitrary weights on $T$. The repetition assertion
then follows by [deleting two centers](paid-centers.md#three-marked-hiltonmilner-centers).
Varying the chosen class at one of the four keeps its block fixed.

## Losing one name at every ordinary point

Let $V$ have $m\ge8$ points, and $A,B$ be two disjoint added
pairs. Use all five-sets taking **at most one point of $A$**.
Require disjoint palettes on disjoint sets. Demand one name,
plus one when the set meets $A$, plus one when it contains
exactly one point of $B$.

Suppose at most $m-1$ names occur, and at most $m-2$ occur
after deleting any one point of $V$. Then **at most $m-2$
occur altogether**.

Indeed if $m-1$ occur, assign each point of $V$ to a name
lost by its deletion. Every use of an assigned name contains
its entire assigned block. Let $r$ names have repeated blocks
of size at least two and $h$ names be free. The repeated blocks
are disjoint, have size at most five, and cover
$s=1+r+h$ points, say $S$. Also $r\ge1$.

On $S\cup A\cup B$ avoid every whole repeated block. Only
$h$ names are available. If $s\le7$, take six points of $V$,
as many as possible in $S$. Split them into disjoint triples
containing no whole block, by splitting one pair from each fully
present block and then balancing the triples. Extend the triples
with complementary choices of one from $A$ and one from $B$.
They need six names where at most
$h+\max(0,6-s)\le5$ are available.

For $s\ge8$, take eight points of $S$ in pairs so that every
fully present block contains a pair. With four or more blocks
choose a pair from each of four of them. Otherwise keep a pair
from each block and fill to eight. Use these pairs together
with $A,B$ for the [matching theorem](matching-cube.md#theorem).
On partial transversals all four added points have weight one,
so $h\ge8$.

Consequently $s\ge12$, since $s\le5r$ and $s=1+r+h$.
A cyclic order containing $A$ as an edge and one edge inside
each repeated block gives $h\ge s-4$ by Schrijver. Thus $r=3$.
Any two blocks total at least $s-5\ge7$. Use the
[extra color from two columns](spare-column.md#theorem) with
$S\cup B$ as ordinary ground, the three repeated blocks forbidden
and $A$ as the two columns. This gives $h\ge s-3$, contradicting
$h=s-4$. This proves the assertion.

## Erasing both pairs

Suppose the split occurs. Write $V$ for the $m=n-8$ ordinary
points and $w=e(T)$. Erase the four Hilton–Milner classes
and their four units. There remain $n-9+w$ names. The only
possible shortfalls are one each at $T+i$ for $i\in A\cup B$.

For $A=\{a,b\}$ the original palettes at $T+a,T+b$ agreed
by [repair](repair.md#one-exception) and had size $w+2$.
Their remaining palettes still agree and have size $w$,
since both classes of $A$ were present and neither class
of $B$ was present. Thus on the five-sets of $V\cup A\cup B$
using at most one point of $A$, at most $n-9=m-1$ names occur.
They have the demands in the preceding lemma. In fact with just
one point of either pair, the corresponding Hilton–Milner
classes served none of these sites through that single point.
With both points of $B$ the two erased units pay for both
erased classes.

For $v\in V$ the site $T+v$ still has at least $w+1$ names.
Thus after deleting $v$ at most $n-10=m-2$ names occur. The
lemma gives the same bound before deleting $v$. Exchange $A,B$
and apply it again.

Now choose one remaining name per ordinary five-set off $T$.
Deleting **any** one ordinary point leaves at most $m-2$ names.
For points of $V$ use $T+v$ as before, and for either pair use
the corresponding lemma. This is exactly the required singleton
bound $p+2$ for $p=(m+4)-8$. As in the
[return to four marks](two-hm.md#returning-to-four-marks),
the sites containing all of $T$ are needed only for this bound.
The [four-mark proof](four-marks.md#what-remains-to-fill) gives
the contradiction.

# Mass ten forces ten units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a minimum-mass first failure at rank five, **if a double
mark occurs the total weight is at most nine**. Thus mass
ten, the [current upper bound](mass-ten.md#theorem), requires
ten distinct unit marks.

## Counting the repeated centers

At weight ten with a double mark the support size $z$ is
five through nine. Keep the
[notation and tests for high mass](mass-ten.md#the-first-count).
There are fewer than six doubles, so the $k$ Hilton–Milner
assignments are at units and $k\le z-5$. If $z\ge8$ there
are fewer than three doubles, so $k+f\le2z-10$. Otherwise
use $k+f\le10$. There are fewer than $n-12$ unassigned
Hilton–Milner classes as before.

Apply the [initial profile and room tests](mass-ten.md#how-many-classes-lose-a-point)
on $16\le n\le30$ with these ranges. Run
`leancap-run python3 -B double_ten.py` and
`leancap-run python3 -B surplus_degrees.py`. The first
[calculation](double_ten.py) gives the following numbers
of profiles with assignments and small two-exception count.

| $(z,k)$ | $(6,1)$ | $(7,1)$ | $(7,2)$ | $(8,3)$ | $(9,2)$ | $(9,3)$ | $(9,4)$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| Count | 2 | 2 | 281 | 7 | 35 | 333 | 897 |

Group the marked Hilton–Milner centers by their blocks.
At a given unit all such classes have the same block.
Indeed two exceptions meet in at least $11-z$ points
since their center is excluded. Each has enough units
for an exchange keeping a common point with the other
exception. For $z=6$ there is just one possible exception.
As in the [block count](mass-ten.md#the-possible-blocks),
different blocks omit one another's centers since any two
five-sets on $z\le9$ points meet. Two singleton groups
cannot have the same five other marks by exchange. When
$k\ge2$ each possible shared exception in the table contains
at least one unit.

A group of at least two centers permits at most one extra
copy in total. Otherwise delete two centers with at least
four copies between them. To have three or more copies at
a singleton center it is necessary to pass the test removing
two unassigned classes at one point with one companion and
keeping $n-1$ points. The only profiles passing this test
have $(z,k)=(7,2)$ or $(z,k,f)=(9,4,4)$. At seven points
both centers share a block, since two singletons would
use the same other five marks. At nine with four centers
a singleton requires the partition $1+3$, treated below
without a bound on its multiplicity.

In all other cases apply the
[group deletion test](mass-ten.md#the-possible-blocks).
The ordinary unassigned centers may repeat, since their
deletion is padded by ordinary points. No mixed blocks or
arrows occur. The following counts include one entry per
choice of sizes of the groups with a repeated center.
**All have $z=9$**.

| Group sizes | Count | Further conditions |
|---|---:|---|
| $1+1$ | 2 | Degree obstruction |
| $1+1+1$ | 167 | $f\ge4$ |
| $1+2$ | 21 | $f=5,\ n\ge20$ |
| $1+3$ | 71 | $f=4$ |
| $2+2$ | 99 | $f\ge3$ |
| $4$ | 2 | Degree obstruction |

In the first and last rows the conditions are exactly
[the degree obstruction on eighteen points](surplus-degrees.md#a-degree-obstruction).
There are four marked Hilton–Milner **classes** counting
copies, $n-18$ ordinary ones, eleven classes with four
common points and four small classes, none with just two
exceptions. The orders are 22 and 23. The
[degree calculation](surplus_degrees.py) excludes both.

## The marks shared by blocks

In the remaining cases let $Y$ be the marks other than the
$k$ centers, and call a unit in $Y$ available if it has an
assigned class with four-set $Q$. There is exactly one
double in $Y$. Write $B,C$ for blocks when there are two.
Every Hilton–Milner exception contains at least three
members of $Y$. At an available unit $i$ in a block $B$
we have either $Q_i\subseteq B-i$ or $Q_i\cap B=\varnothing$.
Indeed if $Q_i$ meets $B$, the class belongs to its common
palette by looking at a unit deletion, so it serves $B-i$.
When $3\le |B\cap C|\le4$ and $i$ lies in both, its
[trace misses both](across-blocks.md#the-shared-point).

For $1+1+1$, $Y$ has six marks and each group takes five,
with distinct omissions. Every available unit belongs to
at least two blocks. Their union contains $Y$, so any three
available units satisfy [the simultaneous transfer](across-blocks.md#paying-the-losses-of-earlier-erasures).
For $1+3$ the singleton block uses all five points of $Y$
and the other uses three. At least two of these three are
units and both are available. Use the same argument with
those two.

### A shared unit and one further unit

For $2+2$ each block takes four of the five points of $Y$.
If the omissions differ, their intersection has size three.
It contains an available unit since $f\ge3$. Take this unit
and one more available unit. For $1+2$ the two blocks use
five and four of the six points of $Y$. If their intersection
has size three it contains at least two available units,
since every unit in $Y$ is available. Take two of these
and one further unit of the five-point part of $Y$.

In both cases the blocks together contain every mark.
The chosen common units therefore have originally ordinary
traces. Let $j$ be the further unit and $T$ the three marks
left over. Take a block containing $j$, using the singleton
block in the $1+2$ case. Its $Y$-part contains exactly two of the three retained
marks.
If $Q_j$ meets the block it lies in that block with $j$
and one other point removed. Thus it contains one or two
of $T$. If it misses the block it can meet $Y$ only in
the one other retained mark. If it misses $Y$ altogether
use simultaneous transfer for all chosen units (if $j$
belongs to both blocks its trace misses both). Otherwise
use [transfer with one further list](mixed-extensions.md#allowing-further-classes-in-the-transfer),
taking just the common units for $A$. The extra order
condition for three groups holds in the $1+2$ case.

### One mark outside both blocks

It remains that $B,C$ meet in four points. Their union
then omits just one mark $v$. For $2+2$ take two available
units in the intersection, possible since at most one of
the available units lies outside it. For $1+2$ take three,
since all units of $Y$ are available. Each trace misses
every mark except possibly $v$. Keep $v$ among the three
remaining marks.

If some chosen traces are originally ordinary, use
[simultaneous transfer with the other lists](mixed-extensions.md#allowing-further-classes-in-the-transfer)
at these units, allowing the extensions of the other traces
to be omitted. If all contain $v$, use
[the three-trace argument](mixed-extensions.md#three-traces-containing-the-same-retained-mark)
for three units. For two simply erase all the chosen classes
and units. The two chosen units pay for all earlier block
losses and [two groups of extensions](across-blocks.md#two-variations-on-the-three-mark-price)
give the contradiction. This completes the exclusion.

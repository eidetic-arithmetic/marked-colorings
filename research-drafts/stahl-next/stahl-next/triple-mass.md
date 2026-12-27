# The mass left by a triple mark

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) of the last
rank-five residue with **a point of weight three**, the total
mass is **seven, eight or nine**. Thus there are only seven
weight patterns, written as partitions:
$$
 (3,1^4),\quad (3,2,1^3),\quad(3,1^5),\quad
 (3,3,1^3),\quad(3,2,2,1^2),\quad(3,2,1^4),\quad(3,1^6).
$$

Use the [charge and assignment notation](paid-centers.md#charges-on-any-smaller-ground)
at $16\le n\le36$. There are $j$ small classes, $d$ large
classes with at most three points common to the exceptions,
$a$ large classes with four common points, and $u$ Hilton–Milner
classes. There are at least five marks and $W\le16$.
Suppose $W\ge10$. Fix a point $x$ of weight three.

## Two further charges under restriction

Use any $m$ points, $12\le m\le n$. One unit of additional
charge in this section means
$$
                \delta_m=\binom{m-8}2-1.
$$
This is the [extra charge](paid-centers.md#charges-on-any-smaller-ground)
of a class counted in $a$ with at least three exceptions, called
a long class. Among the $d$ classes **three exceptions cost one
unit, four or more cost two**, beyond $A_m-T_3(m)$.

Indeed for at least three exceptions there is a common triple
with a [two-vertex cover on the remaining pairs](heavy.md#two-four-sets-suffice-above-triangle-size).
If the center is retained and any exception loses a point, use
the [two forbidden counts](paid-centers.md#charges-on-any-smaller-ground)
and add at most $m-4$ surviving exceptions since the center
is present. The resulting size is at most $T_3(m)-2\delta_m$.
This also holds with the center absent. If all survive, apply
the [pair graph formula](link.md#keeping-the-number-of-exceptions-in-the-price-table)
on $m-4$ points. The two covering vertices can be retained
since they are endpoints of edges. The checker compares all
the rows at and above three edges. It suffices to check sizes
above triangle size since $K_m\le T_3(m)-2\delta_m$.
At twelve and thirteen we need only the formula for the
already known two-vertex cover.

Now count $c$ of the $j$ small classes that have just two
exceptions at some point on the **original** ground. For all
other small classes use [the projection theorem](projection.md#theorem)
without the two-exception row. Their minimum charge at $m=12,13,14,15$
is respectively $36,82,157,270$ and from sixteen on it is at
least $A_m-K_m$. Indeed when two exceptions on the restriction
could qualify for an improvement over triangle size, both are
the entire original list. For the $c$ classes keep the original
projection bound.

### Using the two charges together

Let $\ell$ count long classes among the $a$ and let
$p$ be the sum of extra charge units for the $d$ classes.
After replacing all large classes and the $c$ small ones by
full stars, apply the [local test](paid-centers.md#replay)
with $r=j-c$. Put $b_0=u+2(a+d+c)$. If $r\le2$, the number
of exceptions on $m=9+r$ points is at most
$$
 b_0+(m-6)\ell+(m-5)\lfloor p/2\rfloor+(p\bmod2).
$$
Indeed among $d$ classes allow one extra exception per single
unit or $m-5$ per double. The required amounts are 126, 126
and 85.

At $r=3$ use the stronger requirement
$$
                        b_0+2\ell+p+\lfloor p/2\rfloor\ge42.      \tag{1}
$$
Here one four-set representing all its extensions is charged
four. A class costing two units can therefore be paid for by
five, since it has at most four exceptions or
[a quadruple and one further site](projection.md#longer-lists).
If (1) fails, on any ten or eleven points the actual number
of exceptional incidences is at most $7\cdot41/4<85$.
Thus as in the [sorted test](sorted-link.md#local-exception-budgets)
an intact complementary pair on the first ten forces at least
eleven nonpositive center counts minus weights. Exactly eleven
require at least one remaining unit there and hence 85 losses.
With twelve, ordinary demand alone contradicts
[the square bound](square-cover.md#theorem) for three colors.
All these allowances increase with $\ell,p$ separately.

## Marked centers in blocks

As [before](paid-centers.md#assigning-classes-to-marks) assign
$k$ Hilton–Milner classes to marks and then $f$ of the $a$ classes,
leaving $U=u-k,\ V=a-f$ unassigned. We have $k\le W-3$, since
$x$ would need five other marks of weight at least three.
At $W=10,11,12$ all marked Hilton–Milner centers are units,
since even a double would need mass at least thirteen with $x$.
The support has size at most $W-2$.

Group the $k$ centers by their six-point blocks. At support
size $z\le10$, each pair of exceptions meets except possibly
when $z=10$ and the two exceptions are disjoint. We explain
the latter case below. For $z\le9$ each block omits all centers
in other groups by [equal-weight exchange](thin-three.md#six-point-blocks-of-unit-centers).
Thus each group has at least $k-(z-6)$ centers.

Use $k\le4,6,8$ for $W=10,11,12$ respectively. The first two
bounds follow from [the support-eight theorem](thin-three.md#six-point-blocks-of-unit-centers)
and the [support-nine argument](paid-centers.md#assigning-classes-to-marks).
For the last, nine centers would require support ten, and any
two whose exceptions meet and whose blocks differ omit each
other. If there is a disjoint pair, their two exceptions
partition the ten points. Each center is in the other's
exception, and both are units. Write them as $a,b$. Take a
third center $c$ in the exception at $a$, possible since nine
points are centers. Its exception cannot be the same as at $b$.
Exchanging $a$ for $b$ in that common exception would preserve
the palette while losing the class at $c$. So its exception
meets the one at $a$. Its block must then be the block of $a$.
Its exception contains $a,b$ and thus meets the exception at
$b$ as well. This would identify both blocks, impossible. With
no disjoint pair every group has at least five of the nine
centers, also impossible.

A class counted in $a$ at $x$ needs two more marks of weight
three, hence support at most $W-6$. This excludes an assignment
there for $W=10$, also for $W=11$ if $k\ge1$, and at $W=12$
if $k\ge2$ by [the six-point theorem](two-hm.md#theorem).
In these cases $k+f\le W-3$.

### The first restrictions

Require $U<n-12$ as [in the earlier calculation](paid-centers.md#removing-the-unassigned-classes).
Here the residual support after consuming the $k$ assignments
is at most $W-k-2$. If more than twelve points still have weight,
then $W\ge15$ and $k\le1$. The checker verifies that total
size requires $u>n-10$ at both masses. For $s=1,2$ extra
points of support take $n-12+s$ unassigned classes. Delete
their centers and also $s$ unit points. There
are enough units since the remaining mass is at most sixteen.
Pad with ordinary points. Fewer than 42 losses remain.

Apply the original size and local tests in
[the profile enumeration](paid-centers.md#replay). Only
$W\le12$ remains. Try all $U$ and $m'=n-m-U$ unassigned
four-point classes when $0\le m'\le V$, consuming all assignments.
Use the ten- and eleven-point bounds there. At twelve test
$u+8(m'+f)<42$ or $u\le18$ and $m'+f\le4$ by the
[first row of the mixed table](mixed-lists.md#theorem).

Beyond mass ten only $W=11,k=6,U=n-13$ remains. Each
group has at least three centers. Delete just the $U$
unassigned Hilton–Milner classes, their centers with ordinary
padding, and any assigned classes at these centers. At most
one assigned class per group goes by the
[two-center deletion](paid-centers.md#three-marked-hiltonmilner-centers).
The choice of a duplicate class cannot change its group since
another center of the group is in a block containing its center.
At order thirteen removing an assigned class releases 34 units
of charge and allows one more loss. Each surviving class in
that group incurs at least $\binom73+1=36$ extra charge.
Thus we can test the budget as if all six stayed at full size
and only $U$ exceptions were lost. It fails in every case.

## The last charge test at mass ten

Loop over $0\le c\le j$. Delete $i\le U$ and $t\le V$ unassigned
classes of the two types, with centers and padding as in the
[charge inequality](paid-centers.md#removing-the-unassigned-classes).
Let $m=n-i-t\ge12$. Remove also assigned classes at the
deleted points. Denote their two counts by $h,y$.

When $k=0$, or $k=1,f\le5$, consume all $k$ assignments
and all $f$ if $t>0$. Otherwise the assigned centers are
distinct units. Indeed with $k\ge2$ the support is at least
seven. A possible double then has only $x$ as another point
of at least its weight and cannot be assigned. With $k=1,f=6$
a support of six would require both further doubles to be
assigned and at least two other units, contrary to
[moving the center](moving-hm.md#theorem).

For these unit assignments the possible group sizes are
$$
 (1),\qquad (2)\text{ or }(1,1),\qquad (3)\text{ or }(1,2),
              \qquad(4)
$$
in order of increasing $k$. At three centers, three separate
groups would require eight positive points. Each exception
would be the same set of the five other points. Exchange a
unit of this set for the first center. The palette must stay
the same, yet the second center's class cannot serve the new
site. At four centers use [the two-block exclusion](two-blocks.md#theorem).

In a group of size $g$ let $v$ centers be among the $h$ removed.
At most one per group can result from the $i$ unassigned
Hilton–Milner classes as above. Thus at least
$h-\min(i,\#\{v>0\})$ and also all $y$ other companions
must come from the $t$ selections. Each surviving assigned
class in this group loses at least
$$
                b=v+\max(0,y-(2-k+g))
$$
points of its exception since its block already omits $k-g$
centers. For $b>0$ add $\binom{m-6+b}4-\binom{m-6}4+1$
to the charge for each such class. This gives `companions`.

Initially $\ell+p\le a+2d,\ p\le2d$. For each $i$ take
$t=0$ first. Keep the most permissive slack in (1) of
[the charge calculation](paid-centers.md#removing-the-unassigned-classes)
over all allowed companions, including the higher charge
for $j-c$ small classes. Divide by $\delta_m$ and round down
to bound $\ell+p$. At $t>0$ the same calculation still bounds
$p$. Use at most the current bound on $\ell+p$ long classes
among the $t+y$ removed. The others cost just two sites each,
and the $i+h$ Hilton–Milner classes cost one each. Apply
also the twelve-point test. Keep the best upper bounds and
use them together [in the local comparison](#using-the-two-charges-together),
trying each possible $\ell$ and the largest permitted $p$.

## Replay

Run `leancap-run python3 -B triple_mass.py`. The
[checker](triple_mass.py) counts assignment profiles at the
first successful comparison.

| Mass | Eleven | Ten | Twelve | Six centers | Last charge test |
|---:|---:|---:|---:|---:|---:|
| 10 | 10231 | 10 | 387 | 0 | 957 |
| 11 | 1177 | 0 | 62 | 16 | 0 |
| 12 | 69 | 0 | 0 | 0 | 0 |

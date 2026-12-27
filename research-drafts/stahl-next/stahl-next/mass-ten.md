# At most ten units of weight

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) of
Stahl's last residue at rank five,
$$
                            5\le z\le W\le10,
$$
where $W$ is total weight and $z$ the number of positive
points. Every weight is [at most two](no-triple.md#theorem).

At high mass the size count forces many Hilton–Milner classes.
We keep track of what happens when the classes beyond the
marks are removed. If too few of them are centered at marks
the remaining classes are too small. With many repeated
centers, removing one can shrink several other classes.
The surviving arrangements instead have several blocks
sharing the same marks, which makes it possible to
[transfer classes at those marks](across-blocks.md#the-shared-point).

## The first count

Use $16\le n\le30$ and $W\le16$ from the
[first-failure bounds](five.md#theorems). Assume $W\ge11$.
Use the [original classification](paid-centers.md#charges-on-any-smaller-ground)
and take maximal classes. There are $j$ small classes (at
most triangle size), $d$ large with at most three common
points in the exceptions, $a$ large with four common points,
and $u$ Hilton–Milner classes. Thus
$$
                        j+d+a+u=n-9+W.
$$
Assign at the centers up to their weight, first $k$ of the
$u$ and then $f$ of the $a$. Put $U=u-k,\ V=a-f$.

If $U\ge n-12$ and $W-k\le12$, erase the $k$ assignments
and take $n-12$ further Hilton–Milner classes, deleting
their now ordinary centers and padding by ordinary points.
There are at most $n-12+k<42$ losses, impossible on
[twelve points](ten-losses.md#theorem). If $W-k>12$ the
same exclusion works for $u\ge n-12+W-12$. Indeed if
fewer than twelve marks remain, or exactly twelve, use the
same deletion. Otherwise delete all ordinary points and
enough marks to leave the twelve heaviest. All unassigned
centers are then deleted. With $l$ more units deleted, where
$l\le W-k-12$, erase $n-12+l$ unassigned classes. The order
and weight again give precisely the saving price, with at
most $n-12+k+l<42$ losses.

Thus use $u<n-12+W$ in the
[profile test](paid-centers.md#replay) of total size and
local exception allowances. Every returned profile has
$W\le13$ and $W-\max(0,u-n+13)\le10$. In particular if
$W-k>12$ then $u\ge n-12+W-12$ and we are done. Hence
$U<n-12$ and $W-k\le10$. At $W=13$ the
[sorted counts](triple-units.md#charging-four-remaining-classes)
already exclude every profile, even allowing all $a$
classes to be long and all $d$ to cost two extra units.

For $W=11,12$ put $b=W-z$ for the number of doubles.
A double centering a Hilton–Milner class requires five
other doubles by [repair](repair.md#one-exception). Thus
only six doubles at mass twelve permit this, and then
$k\le7$ by [paying the entire mark](paid-block.md#theorem).
Otherwise all $k$ assignments are at units and
$$
                k\le\min(z-b,z-5+\mathbf1_{z\ge10})
$$
by [six points](two-hm.md#theorem),
[seven](triangle-omissions.md#seven-positive-points),
[eight](missing-pair.md#eight-positive-points),
[nine](nine-centers.md#five-centers) and
[erasure in groups](sink-blocks.md#result).
With fewer than three doubles also $k+f\le z-b$, since a
class at a double with four common points needs two other
doubles by [the last repair](repair.md#exceptions-through-a-common-trace).

For $m=10,11,12$, if $U+V\ge n-m$, erase all assignments,
all $U$ and $n-m-U$ of the $V$. As in
[deletion at any order](no-triple.md#a-deletion-at-any-order)
charge $u$ individual losses and all extensions of
$n-m-U+f$ four-sets. Require respectively 126, 85 and 42
losses, using also the [mixed table](mixed-lists.md#theorem)
in the last case.

## How many classes lose a point

Write $c$ for the small classes with two exceptions at some
point, zero before order 18, as in the
[assignment test](triple-units.md#repeated-centers-and-companions).
At six doubles the sorted counts alone again exclude the
remaining profiles. Otherwise all assigned Hilton–Milner
centers are units. Select $i$ of the $U$ unassigned classes
and delete their centers, padding by ordinary points, with
$m=n-i$. Let $h$ count the assignments at the deleted centers.
Only Hilton–Milner assignments can be involved. Write
$J,D,F,H$ for the four [charges](paid-centers.md#charges-on-any-smaller-ground)
at $m$, using the small charge without the two-exception row
for $j-c$ of the small classes. Put $A_m=\binom{m-1}4$.
If $v$ surviving Hilton–Milner classes lose at least one
point of their exception, the room left is at most
$$
 (m-9)A_m-\binom m5-\sum J-dD-aF-(u-i-h)H
           +i+h-v\left(\binom{m-6}3+1\right).
$$
Here $\sum J$ denotes the $j$ small charges. The $i+h$
term allows one loss per erased class. Require nonnegative
room. Divide by $\binom{m-8}2-1$ for the bound on the total
number of [additional charge units](triple-mass.md#two-further-charges-under-restriction).
Use the smallest such bound in the sorted counts with
$r=j-c$ small classes remaining.

First allow $h=\min(i,k)$ and $v=0$ for every $0\le i\le U$.
Only mass eleven with $z=10,11$ and $k\ge4$ survives. At
these profiles **no two unassigned Hilton–Milner classes
can have the same center**. Indeed taking those two would
allow $m=n-1$ with $h\le1$. Subtract $A_m$ from the room
for the missing class, as in the
[repetition test](triple-units.md#repeated-centers-and-companions).
The result is negative even with $h=1,v=0$.

Let $t$ be the number of marked Hilton–Milner centers used
twice. Now delete all $U-t$ ordinary centers and the first
$h$ of the $t$ repeated centers in any fixed order, for
$0\le h\le t$. Thus $i=U-t+h$. We specify lower bounds
on $v$ for these tests.

### The possible blocks

Every block is inside the set $Z$ of marks. Distinct
centers have distinct exceptions by exchange of any unit
of a repeated exception for its center, since at most one
mark is a double. If $y\in E_x$ and the blocks differ,
$H_y$ misses $E_x$ by
[exchange](sink-blocks.md#which-blocks-leave-a-loss). Thus
$E_y$ misses $E_x$. The reverse containment $x\in E_y$
is then impossible, since erasing the two classes with
their units pays for both exceptional losses. Consequently
$z=11$ and $E_y=Z\setminus B_x$. At a single center two
different exceptions must also be disjoint. Otherwise
exchanging a unit of one exception for the center while
keeping a common point gains the other class.

* If one center uses two different blocks, they meet only
  there and cover $Z$. Every other marked center must use
  the block containing it. Otherwise its exception would
  be the complement of that block, already used at the
  first center. In any group of centers with identical
  duplicate classes on one block, at most one can be
  repeated. Indeed deleting two such points with their four
  classes leaves no exception, contradicting minimal order.
  Hence $t\le3$ in the present case. Delete the center with
  different blocks first. For $h>0$ use $v=k-h$, since every
  surviving assigned class loses that point.
* Otherwise group the $k$ centers by equal blocks. If the
  blocks omit one another's centers, each group has size
  at least $k-(z-6)$, and at most $\binom{z-k}5$ groups
  are singletons, by distinctness of exceptions.
* In the remaining case a block contains a center of
  another block. This is possible only at $z=11$.
  There is at most one such outside center per block, since
  its exception must be the complement. In fact there are
  just two groups. If the first block contains $y$ in the
  second, their union is $Z$ and they meet only at $y$.
  Any further center $w$ belongs to the second block, so
  its block consists of $w$ and the first block minus $y$.
  It contains a center $x$ of the first group. The three
  containments $y\in E_x,w\in E_y,x\in E_w$ pay for all
  three losses on erasing those classes and units, impossible.
  The group sizes in order are $s,r$ with $s\le5,r\le6$.

In the last two cases there is at most one repeated center
per group by the same two-point deletion. A group of six has
none, since its six chosen classes exhaust the common
six-name palette. Delete repeated centers from larger groups
first. For each of the $h$ groups hit count its size minus
one towards $v$, using just the other assigned classes there.

## Replay and final cases

Run `leancap-run python3 -B mass_ten.py`.
The [checker](mass_ten.py) gives the following numbers
of profiles with assignments and $c$ before and after
the initial Hilton–Milner test, including the sorted counts.

| $W$ | $z$ | Before | After |
|---:|---:|---:|---:|
| 11 | 8 | 61 | 0 |
| 11 | 10 | 430 | 26 |
| 11 | 11 | 4381 | 433 |
| 12 | 6 | 17 | 0 |
| 12 | 12 | 104 | 0 |

After the repeated-center test and the group deletions
only **eleven unit marks** remain. Here are all the cases,
counting each profile once per surviving choice of repeated
group sizes (or repeated sides in the last row type).

| Group sizes | Count | Additional conditions used |
|---|---:|---|
| $1+1+1+1$ | 4 | $n=22,23$ |
| $1+1+1+1+1$ | 86 | $f\ge4$ |
| $1+1+1+2$ | 25 | $f\ge4$ |
| $1+2+3$ | 16 | $f\ge4$ |
| $2+2+2$ | 11 | $f\ge4$ |
| $2+2+3$ | 67 | — |
| $2+5$ | 11 | — |
| $(1,6)$ | 19 | $n\ge21,f\ge3$, first center repeated |
| $(2,5)$ | 11 | — |
| $(5,2)$ | 11 | $n\ge21,f\ge3$ |

Parentheses mean the two groups share a point as in the
last block case above. The rows with five and six centers
contradict [the shared point argument](across-blocks.md#five-or-six-centers-among-eleven-units).
All rows with seven contradict
[the seven-center comparisons](seven-blocks.md#the-configurations).

In the first row all four centers repeat, $j=4,c=d=0,a=7$
and $u=n-9$. After deleting all $U$ and their companions,
$m=13$ and the room is at most eight. Each small class
can exceed triangle size on thirteen by at most eight,
so at least three must exceed it. By
[projection](projection.md#theorem) these three have just
three exceptions each on the original ground. Replace them
and all large classes by full stars, leaving one class.
The ten smallest center counts minus weights sum to at
most zero since the total is $n-10$. Each complementary
pair there needs an exception, but on those ten points
$u+6a+9<126$ exceptions are available. This final contradiction
proves the theorem.

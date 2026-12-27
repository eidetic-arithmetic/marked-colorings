# A first failure has only single and double marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) of
Stahl's last residue at rank five, **every mark has weight
at most two**. Thus it suffices to prove
$$
                   \chi_{11}(KG(n,5))=3n-8
                       \qquad(16\le n\le29).
$$
Indeed, completing all the weights to two with stars would
yield an eleven-fold saving at that first failing order.
The interval is the [joint reduction](five.md#theorems).

By [the previous bound](paid-centers.md#result) we need
only exclude a triple mark $x$. The
[restrictions on mass and support](triple-units.md#result),
[exclusion of mass nine](seven-three.md#result) and
[movement to a unit Hilton–Milner center](six-traces.md#result)
leave the following cases. Use $k,f$ for the numbers of
classes assigned at the first two steps below.

| Weights | Orders tested | $k$ | $f$ |
|---|---|---:|---|
| $3,1^4$ | 18–26 | 0 | 0 |
| $3,1^5$ | 19–31 | 1 | 0 or 1, necessarily 1 at 19 |

The second row includes both 30 and 31, which are excluded
separately by [the overlap calculation](thirty.md#result) and
[the two-path calculation](thirtyone.md#result).

## Four more assignments suffice

Use maximal classes and the
[original classification](paid-centers.md#charges-on-any-smaller-ground).
Assign classes up to the weight at each center, taking in
sequence

1. Hilton–Milner classes,
2. other classes above triangle size with four points
   common to the exceptions,
3. all remaining classes with two exceptions, including those
   at or below triangle size, and, **from order 20**, remaining
   classes above triangle size with three exceptions.

Use a point witnessing the two exceptions for each small class
in step 3. The other centers are the chosen maximum-degree
points. Classifications and exception counts are always on
the original ground.

**At most four assignments occur in step 3.** The point $x$
pays for at most three. Among the units other than the
Hilton–Milner center, if present, at most one can have any
eligible class. Through nineteen use
[two exceptions at a unit](two-exception-units.md#result).
Two exceptions sharing four points would already be above
triangle size and counted at step 2, by the
[exact two-exception sizes](triple-units.md#repeated-centers-and-companions).
From twenty use [two short lists](two-short-lists.md#applying-the-result-to-unit-centers).
After the two additional units are erased, the three marks
left in each case are $3,1,1$.

### A deletion at any order

For any $m$ erase all assigned classes together with the
corresponding weight units. Also erase the $n-m$ unassigned
classes of least exception cost from these three steps if
there are enough. Delete the centers of the latter classes,
padding with ordinary points to leave exactly $m$ points.
It suffices that $m$ is at least the number of marks.

All deleted points have residual weight zero. Indeed at a
center with an unassigned class we used the entire original
weight. If $b$ assignments were erased this leaves
$m-9+W-b$ names and total weight $W-b$. At a retained center
the reduction in demand covers the erased assignments on
sites through it. Thus the only possible losses are exceptions
of erased classes. Charge one, two or three for lists of
those sizes and $m-4$ for a long list at step 2, which
requires a fixed four-set. At step 2 we allow the latter
cost from three exceptions onwards. Use these thresholds for
the total loss to be possible.

| $m$ | Required losses | Reason |
|---:|---:|---|
| 10 | 126 | Complementary pairs |
| 11 | 85 | [Eleven-point bound](losses-eleven.md#theorem) |
| 12 | 42 | [Matching bound](ten-losses.md#theorem) |

In testing this, **increase** the step 3 count to four or
the number eligible, whichever is smaller. At each step
take assignments from the most expensive classes first.
These operations can only favor the saving. Increasing the
count removes options for the $n-m$ further deletions, and
if these are still possible it also pays for more losses.
Exchanging a cheaper assignment for a more expensive one
gains at least as much in its cost as can be lost in the
minimum sum over the remaining choices.

## Replay

Run `leancap-run python3 -B no_triple.py`. The
[checker](no_triple.py) uses the original
[profile and assignment test](triple-units.md#replay).
As there, $u-k<n-12$ since otherwise deleting just unassigned
Hilton–Milner classes down to twelve points with the possible
assigned companion contradicts the 42-loss bound.

In each returned row take $\ell$ long lists at step 2,
$g$ three-exception classes among the $d$ large classes with
at most three common points, and $v$ classes there with four
or more exceptions. Enumerate every nonnegative split satisfying
$$
 \ell\le a,\qquad g+v\le d,\qquad
 g+2v\le\mathrm{strict},\qquad \ell+g+2v\le\mathrm{total}
$$
from the [restriction charges](triple-mass.md#two-further-charges-under-restriction).
Write $c$ for the two-exception small classes and $r=j-c$.
In the routine `test` the argument `d` includes $c$.

Before the new deletions, apply the
[sorted-center bounds](triple-mass.md#using-the-two-charges-together)
with these actual counts. Put $s=u+2(a+d+c)+g$, using the
original $d$. At $r=2$ we need $s+5\ell+6v\ge85$, since
on eleven points the two kinds of longer list cost at most
seven and eight sites. At $r=3$ we need $s+2\ell+3v\ge42$,
since in the ordinary square bound these lists cost at most
four and five. No other $r$ besides two through four occurs.

The table counts the first successful exclusion in the
indicated order. **Every split is excluded.**

| Mass | Input rows | Sorted at 11 | Sorted at 12 | Delete to 10 | Delete to 11 | Delete to 12 |
|---:|---:|---:|---:|---:|---:|---:|
| 7 | 480 | 5953 | 3527 | 5047 | 432 | 0 |
| 8 | 236 | 377 | 1168 | 673 | 343 | 61 |

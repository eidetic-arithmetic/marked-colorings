# Only unit marks at fifteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A [minimum-mass first failure](heavy.md#theorem) at order
fifteen has **only unit marks**. Consequently proving
$$
                     \chi_6(KG(15,5))=22
$$
suffices to settle every fold at this order. Indeed a saving
at ordinary demand plus unit marks can be completed to fold six
by adding one star per unmarked point, leaving just 21 colors.
This is a reduction. The equality at fold six is open.

The [triple-mark exclusion](triple-fifteen.md#result) and
[count of double marks](doubles-fifteen.md#result) leave
at most one double. With a double there is
[exactly one surplus point](filled-double.md#result) and
[seven or eight small classes](six-double.md#result).
Use the notation of that proof. In particular $U$ is the
surplus point, $V$ the other fourteen, and full points
in $V$ satisfy $d_v=e_v-c_v=0$. Set $D=\{v\in V:d_v>0\}$.
Use maximal classes throughout.

## The last distributions

Run `leancap-run python3 -B unit_fifteen.py` after
[the six-class calculation](six-double.md#replay). The
[checker](unit_fifteen.py) takes distributions with one
surplus and at least seven small classes, disallowing a common
four-set at every marked center when the support has size five.
There are 43 distributions at seven and one at eight.

If $z$ points are marked, impose the following bounds on
the number of **distinct unit centers** of Hilton–Milner
classes, regardless of multiplicity or the other weights.

* At $z=6$ there is [at most one](two-hm.md#theorem).
* At $z=7,8$ there are [at most $z-4$](thin-three.md#six-point-blocks-of-unit-centers).

This leaves thirteen distributions, all at seven. Use the
same [group charges](six-double.md#enumerating-the-choices)
at $U$ and $V$ and require nonnegative slack on fifteen and
fourteen. The following table gives the remaining counts
and the bound used for the sum of the seven small charges above
their minima on the indicated ground.

| Marks | Distributions | Comparisons | Ground | Extra budget |
|---:|---:|---:|---:|---:|
| 5 | 4 | 4 | 15 | 3 |
| 6 | 5 | 15 | 14 | 31 |

**All seven classes have controlled traces.** On fifteen the
budget is below 55, so take the [original descriptions](wide-fifteen.md#theorem)
of a triangle or a fixed center with a triple and at most
two outliers. On fourteen the budget is below 36, so the same
alternatives apply [after deleting $U$](wide-fourteen.md#theorem).
In either case offer all three vertices of a triangle.

## One class with all choices full and another with one

We have $\sum d_v=2$ and $1\le|D|\le2$. Compute the
[room $B_y$ on thirteen](six-double.md#enumerating-the-choices)
at each $y\in D$. Every appearance of $y$ among a class's
choices costs 245 and a fixed center there costs 365.
For every comparison,
$$
        \sum_{y\in D}\lfloor B_y/245\rfloor\le6,\qquad
        \sum_{y\in D}\lfloor B_y/365\rfloor\le4 .
$$
Thus one class has **all** choices outside $D$. Also at most
four have **no** choice outside $D$, since such classes must
have a fixed center in $D$. Take a second class with a choice
outside $D$. A choice at $U$ is allowed whenever it occurs.

Delete $U$ and one center for each of these two classes, padding
by ordinary points to three deletions, and remove both classes
and all large classes centered at the deleted points. Only
**three** colors above the remaining mass survive. We can hit
both traces by at most two matching edges on the remaining
twelve. For two triangles meeting at a point, every common point
is outside $D$ by the first choice. Use such a point for both
if there is just one, leaving disjoint opposite pairs. If
there are two or more, use two distinct common points to
eliminate both triangles. Disjoint triangles work with any
allowed choices. A pair and a triple, or two triples, always
admit disjoint or equal edges.

For each possible pair of full points in $V$ try every
compatible portion of the large allowances there. Include the
allowances at $U$. Let $a,q$ count individual sites and
four-sets. The maximum of $a+6q$ is ten with five marks and
sixteen with six. Thus two triangles are impossible by
[uniform completion](six-double.md#pricing-the-exceptions).
With one triple the [mixed matching table](mixed-lists.md#theorem)
absorbs $a+2$ sites beside the $q$ four-sets, and with two
triples it absorbs $a+4$, in every comparison. This contradicts
[ten losses on every matching](ten-losses.md#theorem) in
all cases.

## Replaying the reduction

The integrated `leancap-run python3 -B five.py` includes the
Python checks for this reduction. Compare [five.txt](five.txt).
In addition to the earlier replays through [weight three](triple-fifteen.md#result),
run the following in this folder.

```sh
leancap-run bash replay-cycle-cover.sh 11
leancap-run bash replay-cycle-cover.sh 6
leancap-run bash replay-cycle-cover.sh 7
leancap-run bash replay-triple-lists.sh
leancap-run bash replay-mixed-lists.sh
leancap-run bash replay-strict-lists.sh
```

These check the cycle and matching estimates in
[the four-class proof](four-small.md#replay),
[the two-surplus comparison](two-surpluses.md#enumeration),
[the double-surplus exclusion](strict-lists.md#theorem) and
[the six-class proof](six-double.md#replay).

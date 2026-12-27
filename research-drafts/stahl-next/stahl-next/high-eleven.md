# Limiting one-exception families on eleven points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Proposition

Suppose $4+W$ intersecting four-families on eleven points leave at
most 26 missing memberships against $1+e(S)$, with $e$ nonnegative
integral of sum $W$. Take a first failure in order and then in mass.
By the [ten-point theorem](marked-ten.md#theorem) and
[unmarked eleven-point theorem](eleven.md#theorem), $W>0$ and no
family lies in a star. Enlarge the families to maximal ones.
Let $h$ count the size-101 families. Then the only possibilities are

| $W$ | $h$ |
|---|---|
| 1 | 0, 1, 2 |
| 2 | 0, 1, 2, 3 |
| 3 | 3, 4 |

These are necessary conditions. Each size-101 family is a star at
$u$ restricted to sets meeting a fixed four-set $E$ outside $u$, with
$E$ added. This follows from the [large-family list](eleven.md#all-large-nonstars),
which also bounds all smaller maximal nonstars by 92.

Indeed demand minus 26 is $304+120W$. Comparing with $101(4+W)$
gives $W\le5$. For $W=3,4,5$ comparison with
$101h+92(4+W-h)$ forces respectively $h\ge3,6,9$.

## Replacing several classes

Replace $r$ size-101 families by the full stars at their centers.
This adds at most $r$ losses. With $j=4+W-r$ other families,
subtract the stars from demand and clip at zero. The new demand is
$(1-x(S))_+$ where $x_i$ counts replaced centers at $i$ minus $e_i$,
so $\sum x_i=4-j$.

For $j=1$ or 2 we have $26+r\le34$. The eight smallest entries
must sum to at least $2-j$. Otherwise each complementary pair there
needs at least $j+1$ units, forcing at least 35 losses. In increasing
order $x_9$ cannot be negative, and if it is positive the last
three entries sum to at least three, contradicting the total.
Thus $x_9=0$, ruling out $j=1$ immediately. In particular $h<W+3$,
which eliminates $W=5$.

For $j=2$ the first nine entries are zero. The last two must both
be one. Otherwise on ten zeros two colors cover at most
$2\binom93=168$ by Erdős–Ko–Rado, leaving at least 42 losses.
Thus if $h=W+2$, the centers match all marks and leave two more
centers at different points.

## Two finite tests

* At $W=4$ necessarily $h=6$. Replacing all six requires the two
  remaining families to cover at least $126-26-6=94$ sets on the
  nine zeros. Their original sizes sum to at least
  $304+480-606=178$ and each is at most 92. But **the largest union
  on any nine points of such a pair is 93**.
* At $W\le3$, if $h=W+2$, replace just $W$ families whose centers
  cancel the marks. This leaves four unmarked families including
  two size-101 families at distinct centers, with at most
  $26+W\le29$ losses. **Any such four families leave at least 30.**

For the first test use the [pair placements](eleven.md#placing-two-families)
on every pair of types of sizes at most 92 and sum at least 178.
Both sizes are at least 86. Allow any overlap and count the union
on all 55 nine-point subsets for each of 2,334 placements.

For the second test the two fixed families overlap on at most 38
members, since all common members except possibly the two exceptional
ones contain both centers. Use this overlap limit in the same placement
algorithm. Of 17 placements four leave all 126 sets on nine points
for the other two colors, impossible by the
[nine-point theorem](marked-nine.md#theorem). Use the
[two-color deletion test](eleven.md#finishing-with-two-unrestricted-colors)
at budget 29 on the others. All fail in 7,643,006 nodes.

Both tests are in [eleven.cpp](eleven.cpp) and run as part of
`leancap-run bash replay11.sh`. This proves the proposition.

## A constraint on an individual exception

In any first failure as above a size-101 family with center $u$ and
exception $E$ must satisfy
$$
 c(E)\le1+e(E),\qquad
 c(S)\ge1+e(S)\quad(u\in S,\ S\cap E=\varnothing).
$$
Replacing the family by its full star must strictly increase the loss.
Otherwise remove that star, consuming a mark at $u$ or restricting
away from $u$. The only possible increase is one unit at $E$, and
a deficit at any omitted set through $u$ would cancel it. This
argument applies to any one-exception class at any order when both
smaller problems have the required lower bound.

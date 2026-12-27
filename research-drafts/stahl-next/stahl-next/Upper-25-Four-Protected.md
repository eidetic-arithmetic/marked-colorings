# Four protected rows and the marks already paid

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Put unit weights at distinct $x,y$ on $l\ge14$ points and
write $m=l-2$. Take four rows. Three are four-sets and the
last has size at least two and at most four. Give each five-set
demand one plus its weight decreased by the number of rows
it contains. Disjoint sites must have disjoint palettes.

* If there is a pair row, assume all four rows are ordinary
  and disjoint. Otherwise assume every ordinary six-set
  contains a five-set free of rows.
* Let $U$ consist of the ordinary points outside the union of
  the rows. If $U$ is nonempty, assume there is an ordinary
  four-set row $T$ such that **$T+u$ receives at least one
  name for every $u\in U$**.

Then at least **$l-6$ names** are necessary.

The second assumption is useful after paying two of four unit
marks by **two copies of the same row of four marks**. If the
remaining four rows are ordinary, cover all originally ordinary
points, and the four-set $T$ contains no other row, then each
$u\in U$ is one of the paid points. Neither paid row occurs
on $T+u$, so the original demand there is one.

## Removing signs at the unused points

Suppose $b=m-5$ names suffice. Use
[the signed chains](Upper-25-Two-Marks.md#the-permitted-signs)
with all four rows protected, no extra row, and dimension
$d=b+5-s$ at size $s$. There are $b+4<m$ symbols.
Add $T+u$ for each $u\in U$ to the allowed ordinary sites,
choosing one of its names as usual. Forbid $+T$ whenever
$A$ meets $U$, and similarly in reverse. This extra restriction
is preserved on enlargement.

At a clear face, a site containing $A$ and avoiding $B$
can contain a row only in the new case of $T$ with $A$
meeting $U$. It is then an allowed ordinary site. The same
holds in reverse. Thus all the marked sites used on clear
faces are still free of rows. A side of size five with no
allowed site can still be labeled by a contained row with its
permitted sign.

Use the [large faces](Upper-25-Two-Marks.md#the-large-faces)
as before. With a pair row $R$, include the
[blocked six-set rule](Upper-25-Short-Row.md#large-faces-and-row-permissions).
Every seven-set in that case has an allowed site since at
most two of the disjoint rows fit. A blocked six-set contains
the pair and a four-set and hence misses $U$. The added
permissions for $R$ therefore have the same row-cone property
as before. In the absence of a pair use the six-set assumption.

## Completion

Through size five use the earlier constructions unchanged,
including [the pair calculation](Upper-25-Short-Row.md#the-last-three-sizes-with-a-double-pair-sign)
if needed. At sizes six and five when only a pair has both
signs and no row cone is present the other rows have no signs,
a property inherited on enlargement. At size four without a
row cone there is at most one row with both signs. Thus the
[previous completion](Upper-25-Short-Row.md#completion)
gives zero in that case and at size three without a row cone.

At size two on one side, any unmodified four-set row has a
single sign. At opposite singletons, four double signs would
require both points to lie in $U$, but then $T$ has neither
sign. Up to three double rows the previous completion still
applies, reading the facet with all $b$ positive names and
using $+R$ if the pair has both signs. When it has neither
sign it stays absent on every enlargement.

At a singleton belonging to any row, use that row as cone
point. At a positive singleton in $U$, only $-T$ is permitted
for that row. Use this cone and its reversal. This gives the
impossible signed chains and proves the theorem.

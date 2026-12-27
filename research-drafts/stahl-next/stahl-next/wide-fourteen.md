# A triple for the exceptions up to charge 198

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $F$ be an intersecting family of five-sets on fourteen points,
of size $f\ge503$. Put $L=715-f$. Take a maximum-degree point
$x$ and let $g$ count the exceptions, the members missing $x$.

**For $f\ge517$ either all members use at least two points of a
fixed triple, or a triple occurs in all but at most two exceptions.**
In the first case a maximal family is the whole triangle and one
can assign it at any of those three points. The following are more
precise bounds.

* $g\le46$ or $117\le g\le166$. In the upper range a triple containing
  $x$ meets all but at most one member of $F$ at least twice. There
  is no such outlier for $L\le198$.
* In the lower range and $L\le198$, one triple occurs in every
  exception if $g\ge12$. For $g\le11$ it misses at most two.
  For $L\le194$ and $g\ge6$, or $L\le184$ and $g\ge5$, a triple
  misses at most one. For $L\le170$ and $g\ge4$ one occurs in all.
* For $L\le212$ in the lower range use a pair missing at most two
  exceptions when $g\le11$ and a common pair when $12\le g\le18$.
  When $19\le g\le46$ use a triple missing at most two.

Run `leancap-run python3 -B wide_fourteen.py` with the
[thirteen-point bound](wide-thirteen.md#theorem). The common
[shadow tests](thirteen.py) take the number of points off $x$
as a parameter, defaulting to twelve for the earlier calculation.

## Variance and shadows

The Kruskal–Katona bound $K(g,8,4)\le L+g$ counts four-sets
forbidden at $x$ by the complementary eight-sets on thirteen
points. For $g\ge167$ and $L\le212$ it gives maximum degree
at most $715-K(g,8,4)\le266$. Every degree would be at least
$f-387$. Indeed deleting a point and retaining at least 388
members would give diversity at least $388-266=122$, impossible
by [the gap at thirteen](wide-thirteen.md#locating-the-gap-in-diversity).

In the [degree variance calculation](thirteen.md#excluding-high-diversity)
the first two eigenvalues now are $126,-70$, the remaining ones
at least $-15$, and the point incidence Gram matrix is
$495I+220J$. Thus
$$
  9(141f^2/2002-15f)\le
  \sum_i(d_i-5f/14)^2\le14(266-5f/14)(5f/14-f+387),
$$
impossible for $503\le f\le715$. Checking the shadow bound up
to 166 gives the two ranges in the theorem.

For $g\ge19$ use the
[two-point test](thirteen.md#forcing-two-or-three-frequent-points)
with complementary rank eight. If an exception degree is $b$,
the number of forbidden four-sets containing that point is at
least $h(b)=K(g-b,7,3)$. In the two-point formula increase each
complementary rank by one. After fixing $t$ high degrees and the
largest remaining one $d$, there are $12-t$ further points.
For these test the same inequality with the nonnegative
coefficients in `SLOPES` in [the checker](wide_fourteen.py).

At limit 198 this forces three points of degree $g$ throughout
the lower range starting at 19. At 212 in the same range, except
for 33 through 36, two points have degree $g$ and a third has
degree at least $g-1$. In the upper range two points have degree
at least $g-1$.

## Four-sets covering a family of triples

At $33\le g\le36$ and limit 212 one exception degree is $g$
and a second is at least $g-1$. Suppose there are just two
points reaching $g-1$. The one-point test bounds the remaining
degrees by ten and the two-point test bounds their mutual
codegrees by two.

Remove the two frequent points from the at least $g-1$ exceptions
containing both. The resulting triples on eleven points have
degree sum at least 96. At least
$\binom{11}4-(g+212)\ge2$ distinct four-sets meet every triple,
by taking members through $x$ avoiding the two frequent points
and removing $x$. Given such a four-set, each outside point
has degree at most eight in the triples, by summing the four
codegrees. The total degree is at most $4\cdot10+7\cdot8=96$.
Equality identifies the four-set as the four points of degree
ten. This contradicts the existence of two choices. A third
degree therefore reaches $g-1$, which gives the claimed trace.

## Near a triangle

In the upper range let $y,z$ be the two frequent points.
There are at least $g-2\ge115$ exceptions through $yz$ among
$\binom{11}3=165$ possibilities. Three members using $x$ alone
out of $xyz$ would forbid at least $K(3,7,3)=55$, too many.
Thus at most two do so, giving at most four members outside
the triangle in total.

As in [the argument at thirteen](wide-thirteen.md#freedom-to-choose-a-triangle-center),
if two different pairs in the triple are affected, the size is
at most $550-2\binom73+4<503$. Otherwise the outliers all use
the same single point of the triple and there are at most two.
Two would give size at most $550-K(2,7,3)+2=502$. Even one
gives at most $550-35+1=516$.

## Short exception families

Up to three exceptions need only a trace inside one exception
for the allowance of two misses. Run the
[greedy prefix test](thirteen.md#small-exception-lists) on
thirteen points off the center for the remaining small values.

| $L$ at most | $g$ | Trace size | Misses | Prefixes |
|---:|---:|---:|---:|---:|
| 170 | 4–11 | 3 | 0 | 454 |
| 184 | 5–11 | 3 | 1 | 1752 |
| 194 | 6–11 | 3 | 1 | 5003 |
| 198 | 4–11 | 3 | 2 | 12912 |
| 198 | 12–18 | 3 | 0 | 45509 |
| 212 | 4–11 | 2 | 2 | 13920 |
| 212 | 12–18 | 2 | 0 | 27125 |

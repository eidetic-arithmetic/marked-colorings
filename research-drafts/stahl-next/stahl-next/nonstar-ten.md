# A stronger marked bound without stars

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On ten points suppose every intersecting four-family in the list
has empty total intersection. Use $3+W$ families and demand $1+e(S)$
with nonnegative integral point weights of mass $W$. Then the loss
is at least

* **29** if $W=1$,
* **28** if $W=2$.

These lower bounds also hold when the families are restrictions of
nonstars on a larger set, even though the restrictions themselves may
have common points. The [unrestricted minimum](marked-ten.md#theorem)
is 27 in each case.

## Restriction while preserving diversity

The diversity of a family is the least, over points, of the number
of members missing that point.

**Lemma.** For $1\le t\le4$, restrict an intersecting four-family of
diversity at least $t$ to any ground set of size at least eight. The
restriction is contained in an intersecting four-family there of
diversity at least $t$.

It suffices to delete one point $z$, leaving $U$. If some $u\in U$
now has only $h<t$ exceptions, keep those $h$ four-sets. Choose
$t-h$ more exceptions from the old family, all containing $z$.
Their traces on $U$ are distinct triples missing $u$, each meeting
every retained exception. Extend them to distinct four-sets in
$U-u$, also different from the retained exceptions, as follows.

Give all new sets a common point $y\ne u$. A trace missing $y$ has
its extension fixed. To avoid equality with a retained exception
this excludes at most $h(t-h)\le4$ choices of $y$ among at least
seven. Traces containing $y$ can be extended last in any order.
Each has at least four choices, with at most three sets to avoid.

For $t\ge2$ we can arrange that two of the $t$ exceptions meet in
at least two points. If two of the original triples and retained
sets already meet twice, the preceding construction suffices. In
the other case, no trace lies in a retained set, so there are no
excluded choices of $y$.

* If $h>0$, choose $y$ in a retained set outside one specified trace.
  The trace already hits that set, so its extension hits it twice.
* If $h=0$, take traces $P,Q$. Choose $y\in P\setminus Q$ and extend
  $P$ by a point of $Q\setminus P$. This cannot coincide with a fixed
  extension of a trace missing $y$, since then that trace would meet
  $P$ twice. The extensions of $P,Q$ meet twice.

Take these $t$ exceptions and all sets through $u$ meeting them all.
This intersecting family contains the restriction. For $v\ne u$ we
can find at least four sets through $u$ avoiding $v$. For $t=1$
choose a point in the exception outside $v$. For $t\ge2$ choose
a point outside $v$ common to the two exceptions just identified.
At most two more exceptions remain to be hit. If one point outside
$v$ suffices, at most three points including $u$ have been specified,
giving at least four completions. Otherwise the two unhit exceptions
are disjoint after omitting $v$, with at least three choices each.
This proves the lemma. In particular $t=1$ suffices for the theorem.

## One mark

Write $z$ for the mark. Enlarge every family to a maximal intersecting
family and suppose there are at most 28 losses. The [ten-point
list](marked-ten.md#generating-the-large-families) gives size at most
70 except for size 75 with one exception to a star. A size-75 color
at an unmarked point would leave at most 29 losses on nine points
after dropping it and the point. This contradicts the
[nine-point theorem](marked-nine.md#theorem). Two at $z$ are
excluded by [extending an equality pair](marked-nine.md#extending-an-equality-pair).

Choose the size-75 color first if present. In the remaining steps
use the [residual demand rule](marked-ten.md#selecting-a-color-by-the-number-of-memberships-it-still-supplies)
with budget 28 and sizes at most 70. From total demand 294, the
cutoff with four colors is 67 and with three at least 64. With two
colors left, use the same eight- and nine-point tests, now requiring
at least 99 units on eight or at least 125 occupied sites on nine
to discard a case. If the cutoff is at least 62, place another color
and test an arbitrary last color. Below 62, demand has mass at most
150. Test both remaining colors at once by
[deletion to a bipartite graph](eleven.md#finishing-with-two-unrestricted-colors),
allowing any intersecting families. A double demand uses two adjacent
copies. This graph test is independent of the eleven-point result.

| Size-75 colors | Counts after zero, one and two choices | Excluded on eight or nine | Two-color tests | Last-color tests |
|---|---|---|---|---|
| 0 | 1, 25, 9,417 | 542 | 0 | 432,003 |
| 1 | 1, 1, 1,240 | 55 | 82 | 287,088 |

The two-color tests take 454,596,852 recursive calls. All tests
exclude the budget of 28.

## Two units

A loss of at most 27 requires at least $210+2\cdot84-27=351$
memberships. Five nonstars of size at most 70 do not suffice. Again
a size-75 color at an unmarked point would contradict the nine-point
theorem. Replace one at a marked point by its star and remove that
color and a mark. The four remaining nonstars would leave at most
28 losses at one mark, contrary to the first part.

## Replay

Run [marked_small.cpp](marked_small.cpp) first as in the
[ten-point replay](marked-ten.md#replay), then with the argument
`boundary` for the strengthened calculation.

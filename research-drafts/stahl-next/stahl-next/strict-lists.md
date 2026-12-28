# Two surplus points must both have weight one

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
points with two surplus points, **both surplus points are unit
marks**. Each is the center of two large classes. This leaves
the first six of the [eight distributions](two-surpluses.md#result).
Here a large class has size above 726 and we assign it to a
maximum-degree point.

The proof combines two facts. At a uniquely heaviest mark,
triples common to the exceptions of different classes are
disjoint or equal. On ten ordinary points, four triples can
account for at most 78 complementary pairs.

## Disjoint or identical triples

Fix a point $x$ carrying a strictly greater weight than every
other point. Suppose two colors have all their exceptions
off $x$ through respective triples $T,T'$. If these triples
intersect, the union of the two lists is intersecting. Replace
the two lists by their intersection and union. On sites through
$x$ do the reverse, taking the union and intersection respectively.
As in [nesting](laminar.md#a-nesting-lemma-at-any-one-point)
this preserves every membership count and both new colors are
intersecting.

If $T\ne T'$, all exceptions of the first new color contain a
fixed four-set inside $T\cup T'$. This is impossible by
[one-trace repair](repair.md#exceptions-through-a-common-trace)
since every possible last point has smaller weight than $x$.
An empty intersection list permits immediate deletion together
with a unit of weight. Thus any two such triples are disjoint
or identical. This applies to each pair in the original cover.

## A pair beside five four-sets

On twelve points prescribe a pair $P$, a list of $q$ four-sets
and $h$ individual sites. Count the extensions of each four-set
and every individual site, with repetitions. Call an extra site
close to a four-set if they meet in at least three points. There
is a perfect matching containing $P$ and retaining at most nine
entries in each of the following cases.

* $q=3,h=10$. One site is close to a listed four-set.
* $q=5,h=3$. Assign the three sites to three distinct list
  positions, each close to its assigned four-set.
* $q=5,h=4$. In three distinct list positions choose one triple
  per four-set, any two of these triples equal or disjoint. Three
  sites contain the respective triples. The fourth is close to
  the four-set in a fourth position.

Also, **one prescribed triple** in place of the pair allows
six four-sets and three arbitrary sites.

Run `leancap-run bash replay-strict-lists.sh`. The proof in
[strict_lists.cpp](strict_lists.cpp) starts with the
[mixed matching test](mixed-lists.md#choosing-a-pool), using
[pools](matching_pools.hpp) retaining exactly zero, one or two
of the four-sets. Use the same enumeration by membership cells,
including repeated four-sets. For the prescribed triple, all
22835667 comparisons on 163161 lists pass without using any
restrictions on the sites.

For $q=3$ only two of 452 comparisons need a refinement.
Try each choice of the designated four-set and replace one
maximum frequency by the maximum among close sites. Some pool
then satisfies the strict bound.

For $q=5$ there are 208645 comparisons of a pair with the
5621 lists. With three sites there are 12 exceptions to the
basic test, with four sites there are 18. In these comparisons
no matching containing $P$ retains fewer than two four-sets.
Use all those retaining exactly two. Each such matching already
costs eight, so a failure would require the extra sites to cover
every matching in this pool at least twice, where a site covers
a matching if it is retained.

Try all choices of the three positions, and with four sites
also all choices of the three triples (four options each)
respecting the disjointness condition and of the fourth position.
For each free slot the site must contain the given triple or be
close to its four-set as appropriate. In `cover` maintain two
disjoint sets of matchings, those needing two more sites and
those needing one. Among the remaining $r$ slots at least one
must cover at least $D/r$ still needy matchings, where $D$ is
the sum of the remaining needs. Reject if even the sum of the
separate maximum frequencies falls short. Otherwise try every
slot and every site for it reaching the average. Update the
two sets exactly and repeat. No choice covers twice. There are
16710 calls including the starting positions.

## The two distributions

Suppose one of the two surplus points is a double mark $x$.
By [the eight distributions](two-surpluses.md#result) there
are four other marks, all units. The other surplus point $y$
is one of them. No ordinary point centers a large class.
At $x$ there are three strict large classes and at $y$ two
other large classes. Let $j$ count the small classes.

Run `leancap-run python3 -B strict_surplus.py` after the
[two-surplus tests](two-surpluses.md#enumeration). For the five
large classes at $x,y$ use the same table of losses, writing
$(h,q)$ for the sites and four-sets. The last column bounds
the sum of small charges above $275j$ on fifteen.

| $j$ | $(10,3)$ | $(3,5)$ | $(4,5)$ | Extra charge |
|---:|---:|---:|---:|---:|
| 5 | 5 | 12 | 4 | 103 |
| 6 | 0 | 1 | 0 | 8 |

Call a small class medium if it costs at most 329. By
[the size bound on fifteen](wide-fifteen.md#theorem) it lies
in a triangle or has a center with a triple through all but
at most two exceptions.

**No such center can be ordinary**, including any vertex of a
triangle. Otherwise delete it and $x,y$, the medium class and
the five large classes there. On twelve points this leaves
three colors above the remaining mass. For a nontriangle the
[triple and five lists](triple-lists.md#theorem) absorb the
exceptions down to nine, contradicting
[ten losses on every matching](ten-losses.md#theorem).

For a triangle prescribe the opposite pair. If it is lost,
prescribe any pair. Apply the preceding matching test.

* At $(10,3)$ the two lists not using four-sets contribute
  at most eight sites. Thus some list has a four-set and an
  outlier, which is close.
* At $(3,5)$ each of the three strict lists uses a four-set and
  an outlier. At $(4,5)$ so does one further list. These lists
  [share a triple internally](heavy.md#two-four-sets-suffice-above-triangle-size),
  contained in the [designated four-set](projection.md#longer-lists)
  and the outlier. At $x$ the three triples are pairwise equal
  or disjoint as proved above.

If a four-set disappears, the [unrestricted pair row](mixed-lists.md#theorem)
suffices. If only outliers disappear one can pad their slots by
arbitrary sites satisfying the same conditions.

## Four triples and complementary pairs

On the ten ordinary points a medium class inside a triangle
contributes nothing. Any other medium class contributes at
most $\binom72+b=21+b$ sites, with $b\le2$ outliers from a triple.
Each large class contributes at most seven sites. Thus if all
small classes are medium, even $6\cdot23+7\cdot7<252$.
By the extra charge column only $j=5$ with exactly one class
outside the medium range remains.

Each complementary pair has a member outside this last class.
If one of the four medium classes is a triangle or has at most
three exceptions at its marked center, the four medium and
seven large classes together meet at most
$$
                   3+3\cdot23+7\cdot7=121<126
$$
pairs. We may thus assume every medium class has at least
four exceptions. This is needed for the zero-outlier clause
at charge at most 281 in the [size bound](wide-fifteen.md#theorem).
See the [short-list example and check](Fifteen-Repairs.md#short-lists-at-a-marked-center).
Each triple accounts for 21 pairs containing it on one side.
Two triples account for at least six common pairs if they
coincide, meet in two points or are disjoint. In the disjoint
case choose the two additional points of one side from the
four unused points. Thus four triples together account for
at most $4\cdot21-6=78$ pairs unless they all meet pairwise
in exactly one point. In that case each pair of triples has one
common complementary pair, and the six overlaps are distinct.
Indeed any three triples would need to lie on the same side,
but their union has at least six points. This gives the same
bound. Use arbitrary triples for absent ones.

Count all other errors on ten points by a number $E$. Each
large class contributes $a+6q$ from its own loss row, each
medium class its outlier allowance $b$. The large charges are
at least $199+8(a+6q)$ at a strict center and $152+8(a+6q)$
elsewhere. The medium charges are at least $274+8b$, using
the allowances $0,1,2$ starting respectively at charges
$275,282,305$. Hence
$$
      3003\ge3\cdot199+4\cdot152+4\cdot274+330+8E ,
      \qquad E\le46 .
$$
At most $78+46=124$ of the required 126 pairs are accounted
for. This contradiction excludes both distributions.

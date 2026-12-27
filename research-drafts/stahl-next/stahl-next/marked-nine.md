# Thirty losses at nine points for every weighting

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every nonnegative integral weighting $e$ of nine points, put
$W=\sum e_i$. The minimum total deficit of $2+W$ intersecting
families of four-sets against $1+e(S)$ is **30**. This also gives
the exact loss at fold $4q-3$ with extra marks by adding $q-1$ to
each weight. The [previous proof](six.md#no-marked-improvement-at-nine-points)
gave 27 as a lower bound for arbitrary marks and 30 for zero marks.

Take disjoint groups of sizes three and five and a spare point. Use
the two strict majorities and add $e_i$ full stars at $i$. The misses
use the spare, one from the first group and two from the second, giving
$3\binom52=30$.

For the lower bound suppose the loss is at most 29 with $W$ least.
Fill any star-contained family and remove it, consuming one mark or
restricting away from its unmarked center. The first alternative
contradicts minimality, the second leaves only $1+W$ colors for
$2+W$ demands on each of the 35 complementary pairs on eight points.
Enlarge all families to maximal intersecting families. By Hilton–Milner
each has size at most 53, so
$$
 97+56W\le 53(2+W),\qquad W\le3.
$$

## Two or three mark units

Any class of size above 51 has size 53 with a single exception to
a star, by the calculation below. At $W=2$ the slack in the size
bound is three, so at least three classes have size 53. At $W=3$
there is zero slack. In either case replace $W+1$ of these classes
by stars, adding at most four losses. Write $x_i$ for the resulting
multiplicities of centers minus the marks. They sum to one. Omit
a point with $x_i\ge1$. Each complementary pair on the other eight
needs at least two units after subtracting the stars, since the
remaining entries sum to at most zero. One class supplies at most
one per pair, contradicting $29+4<35$.

## Zero or one mark unit

By [Frankl–Wang, Theorem 1.9 and Example 1.7](https://arxiv.org/pdf/2605.08603#page=3)
a four-uniform intersecting family with covering number at least
three on nine points has size at most $13\cdot9-69=48$.
[Generate every larger nonstar maximal family](marked-ten.md#generating-the-large-families)
using a transversal pair. There are 21 sets containing the pair and
two links of triples on seven points, of combined size at least 28.
The larger link must retain at least 14 triples throughout the closure
search. The 2,933 link pairs give these distinct labeled families.

| Size | 53 | 52 | 51 | 50 | 49 |
|---|---|---|---|---|---|
| Count | 630 | 0 | 5,628 | 21,420 | 74,340 |

The checker tests the one-exception property at size 53. Use the
[residual demand rule](marked-ten.md#selecting-a-color-by-the-number-of-memberships-it-still-supplies)
with loss budget 29.

* With no marks, two colors must cover at least 97 sites, so one
  has size at least 49. Relabeling its remainder by point degrees
  leaves 24 vectors to check.
* With one mark, three colors must supply at least 153 units.
  One has size at least 51. The 12 relabeled remainders need at
  least $153-53=100$ further units. For each, try all colors paying
  at least half the remaining requirement, rounded up. This is at
  least 50, so all such maximal families have been generated.

The arbitrary last color must pay the support except for a vertex
cover in the disjointness graph. Charge any remaining repeated units
before testing that cover. As in the [ten-point check](marked-ten.md#one-and-two-units),
first pack disjoint edges, then branch on deleting a maximum-degree
vertex or all its neighbors if needed. All 24 and 28,168 respective
last-color tests exclude a loss of 29.

Run [marked_small.cpp](marked_small.cpp) with the [replay commands](marked-ten.md#replay).
The nine-point computation runs first and is independent of the earlier
nine-point flow argument and of the ten-point theorem.

## Extending an equality pair

**Lemma.** Let two intersecting families on nine points cover 96
four-sets. For **each** uncovered four-set $E$ there is a triple $T$
disjoint from $E$ such that each family has a member disjoint from $T$.
Thus on adding a new point $z$, the extension $T+z$ is forbidden to
both colors by their old members.

Suppose otherwise. Assign each triple in the five-set outside $E$
to a color whose entire family it meets. Add all six four-set
extensions of that triple on the nine points to its color. This is
legal because the assigned triples all meet one another. Enlarge
the two families to maximal ones. The union cannot grow by the
[theorem](#theorem), so $E$ stays uncovered. Neither family can lie
in a star since on the other eight points the second family alone
would leave at least 35 misses.

One family has size at least 49. Indeed if both have size at most 48,
they have size 48 and are disjoint as families. Two triples differing
by a swap must then be assigned the same color since their union is
a common extension. The swap graph on triples of a five-set is
connected. A family meeting all ten triples has at least three points
of that five-set in each member and hence has size at most
$\binom53\cdot4+\binom54=45$, a contradiction.

Use the [large-family list](#zero-or-one-mark-unit) for the larger
family $A$. Try each $E$ outside it. Whenever $A$ does not contain
all six extensions of $T$, the other family must meet $T$. Keep
as possible new coverage just the sets outside $A$ other than $E$
meeting all such triples. Charge every other set outside $A$ as a
miss. The [same last-color test](marked-ten.md#one-and-two-units)
on the possible sets rules out a total of 30 misses in all 1,824
cases from the 24 relabeled families. Only 530 require a vertex-cover
test after charging the forced misses. See the function
`equality_nine` in [marked_small.cpp](marked_small.cpp).

**Application.** Mark $z$ once on ten points. If two of the four
colors have at most one member each away from $z$, the loss is at
least **29**. Otherwise the other two colors cover 96 sets on the
nine old points, both exceptions are distinct old misses, and no
loss through $z$ is affordable. Apply the lemma to one exception.
Its forbidden extension through $z$ is also disjoint from that
exception. Only one color is left for two units there.

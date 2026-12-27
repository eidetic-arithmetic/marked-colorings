# Two unpaid marks at fifteen are impossible

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

A [minimum-mass first failure](heavy.md#theorem) at fifteen
points has **eight or nine small classes**. The
[one surplus point](filled-units.md#result) has one more large
class than its weight and [all marks are units](unit-fifteen.md#result).
After assigning the large classes **three or four marks remain
unpaid**.

By [the six-class result](six-units.md#result) it suffices to
exclude seven small classes with two unpaid points $x,y$.
Write $U$ for the surplus point. Keep the [same charges and
choices of center](six-units.md#charges-and-descriptions), on
fifteen and on the fourteen points off $U$. The different
restrictions may lead to different choices. Run
`leancap-run python3 -B two_unpaid.py` after the cited checks.

## A cycle hitting two short traces

On fourteen points prescribe $a$ five-sets and $q$ four-sets.
In addition prescribe two triples, a triple and a pair, or
two **disjoint** pairs. There is a cycle making all prescribed
sets unstable under these respective bounds.

| Short traces | Sufficient condition |
|---|---|
| Two triples | $33a+98q<504$ |
| Either other case | $6a+16q<72$ |

Choose matching edges to hit both short traces. On a uniform
completion count one for each retained five-set and two for
each retained four-set. It suffices that the expectation is
strictly below eight, by the [seven-pair completion](paired-fourteen.md#completing-a-perfect-matching).

If there is a common edge, prescribe just that edge. The two
retention probabilities are at most $16/33,8/11$.
Otherwise with a prescribed pair take the two disjoint edges,
choosing the edge of the triple off the pair. For a $k$-set
that meets these two edges without containing either, at
least $k-2$ points remain to be tested on ten points. The
probabilities are at most $2/3,8/9$ respectively. These use
$R(n,h)=2^h\binom{n/2}h/\binom nh$ for $h$ specified points
to survive a uniform matching.

For disjoint triples choose the two edges independently and
uniformly. **If the triples meet in one point, require that
point to be used.** Choose the triple using it and the other
endpoint in that triple independently and uniformly. The
opposite edge in the second triple is forced. Here are the
maximum probabilities, checked by `retention` in the code.

| Shared points | Edge choices | Five-set | Four-set |
|---:|---:|---:|---:|
| 0 | 9 | $272/567$ | $416/567$ |
| 1 | 4 | $11/21$ | $7/9$ |

For each intersection of the site with the union of the
triples, average zero if an edge hits twice and $R(10,k-s)$
otherwise, where $s$ counts the site's points in the two
edges. Thus for triples the expected cost is at most
$11a/21+14q/9$. Both bounds follow.

## Pairwise tests on the seven classes

Call any point outside $\{x,y\}$ full. A described class
offers either one fixed center with a triple and one or two
outliers or three triangle vertices with an opposite pair.
We can now test **any two** described classes.

### Deleting two full choices

If each class offers a full point, we can use the
[deletion test](six-units.md#the-deletion-test-for-full-choices)
with those points and $U$. With at most one triangle try any
choice giving $a+6q\le17$ or the mixed matching bound, where
the prices include the medium outliers. This requires just
the two chosen points to be full.

For two triangles a common full vertex is impossible. If
there is another full vertex in their union, delete it and
the common one, using the latter for the triangle not using
the former. At most one pair survives, so the one-pair
bound applies even for four large lists. Otherwise both
triangles have opposite pair $xy$, which can be hit with
one edge. Indeed **any** two triangles containing both $x,y$
are excluded, by deleting their respective full vertices
and hitting $xy$.

Thus with no common unpaid point we may assume the triangles
are disjoint. Try any full choices giving $a+6q\le17$, since
the two opposite edges can be taken. When there is just one
common unpaid point and no known common full point, omit
this test.

### Assigning the two unpaid points

If the two classes can be assigned to $x,y$, replace them and
all large classes by stars, then delete $U$. Five classes
must cover the ordinary five-sets on fourteen up to the
exception lists. When both assigned classes are triangles
their opposite pairs are disjoint. A shared point could
be neither $x$ nor $y$ and a shared full vertex was excluded
above.

Try the [large-list splits](paid-fifteen.md#charging-the-lists),
one pair per assigned triangle and a triple with the indicated
outliers per assigned nontriangle. Apply the [linear forest
test](five.md#a-general-cycle-lemma) or, when the large lists
use just sites and four-sets, the short-trace bound here.
A successful cycle contradicts Schrijver's theorem.

## Enumeration

The checker uses the [individual prices](six-units.md#charges-and-descriptions)
at each full mark other than $U$ and the sum of the prices at
$U$. Keep positions for these full marks and for $x,y$. One
additional position represents an ordinary point or $U$. It
may repeat in a triangle or across classes and we do not charge
it any room or assume any actual point is shared.

For each of the two grounds try descriptions in nondecreasing
extra cost. Enumerate a multiset, pruning a branch if it
exceeds any room, admits any of the pairwise exclusions or
cannot pay the next cost for all remaining classes. Accept
the partial choice if the remaining classes can all be
undescribed. The search first tests only full deletions.
Of 1365 budgets, 128 pass on both grounds.

For these 128 refine each large row to the original exception
length and common intersection, retaining the lower charge
at fifteen. In `refinements`, try all ordered decompositions
of the sum at $U$ and refine each other row separately.
Use the same [undominated list table](paid-fifteen.md#charging-the-lists)
as for six small classes. It distinguishes two exceptions
meeting in three, two or one points, and three exceptions
with three or two common points. Long lists through a triple
are kept separate from shorter ones. For equal multisets
of refined lists use the largest residual budget. Keep the
original deletion allowances, which are valid independently
of the finer charges.

Now include the assignment test using these large lists
on either ground. On fifteen use the residual budget after
refinement, and on fourteen retain the original budget on
that ground. Of 803 comparisons, 802 fail on fifteen and
the last fails on fourteen. This proves the result.

# When several colors share a transversal

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Continue [the exact extension rule](six.md#what-remains-at-higher-orders).
Fix the outer classes and a pair a,b. Suppose k colors have no outer members.
Fix legal uses of every other color, including on the two single-endpoint
layers. Subtract them from the demands and clip at zero, obtaining d(v).
Join opposite endpoint copies of disjoint triples. Every shared color may
occupy any independent set of this bipartite graph. Fill every both-endpoint
set in all k colors and account separately for its residual and the outer loss.

## An exact sum of matchings

More generally let G be **any** bipartite conflict graph, with k interchangeable
independent sets, a vertex usable once in each, and arbitrary nonnegative
integer demand d. In layer j from 1 to k retain left vertices with d ≥ j
and right vertices with d ≥ k+1−j. Write Gⱼ for the induced graph.
The minimum total uncovered demand is

$$
\sum_v (d(v)-k)_+ + \sum_{j=1}^k \nu(G_j).
$$

Indeed, if x(v) colors serve v, then x(u)+x(v) ≤ k across each edge.
Discard service above demand. Replace each left choice by the first x
colors and each right choice by the last x. Disjointness survives every
edge simultaneously. Now each color j occupies only retained vertices,
so misses at least a minimum vertex cover there. Conversely take a maximum
independent set in every Gⱼ and give it color j. No vertex receives more
than its demand because only min(d,k) layers retained it. No nesting of
the independently chosen sets is required. Apply König's theorem.
Vertex prices work too, replacing matching size by minimum weighted cover
(or the dual edge packing with vertex capacities).

Thus one can also optimize over arbitrary color lists. Group colors with
identical eligibility, split each site's integer demand among groups, and
minimize the sum of the displayed optima on the eligible subgraphs, charging
ineligible assignments in full. Any service can be assigned to its own
group up to demand, distributing the uncovered remainder arbitrarily.
Conversely the union of group solutions covers at least the credited service.
The allocation is a genuine remaining optimization. For a cheap bound,
grant all other eligible colors at once and apply the formula to one group.
If the other eligibility sets are each intersecting on triples this grant
is simultaneously feasible and the bound is exact on the single layers.

## A marked calculation at order ten

Mark a once. On outer points 0 through 7 take E = {0,1,2,3}.
Of the four colors two share a,b. For i = 6,7 take as outer class E
and all four-sets containing i and meeting E. These intersecting classes
miss 15 outer sets (14 inside 0 through 5 and the complement of E).
A triple eligible for i must meet E and contain i. Otherwise an outer
set through i disjoint from the triple can include a remaining point
of E. Conversely these conditions suffice. Use both endpoint copies
whenever eligible. Both-endpoint demand two is free from the shared pair.

Granting one shared color everywhere and testing only green gives 15,
since the right residual vanishes. Testing both gives **exactly 37**.
The first layer is empty on the right. The second is the bipartite double
of disjointness on the 20 triples inside 0 through 5 and the four triples
inside 4 through 7. I initially expected a perfect matching of 24.
The six triples containing 4 and 5 have only four neighbors, the triples
of E. For 22, pair complementary triples inside the first six, replacing
the pair 014 and 235 by 014 with 567 and 235 with 467. Take both
orientations. This rules out loss 26 for these outer data. It does not
minimize over other outer classes.

## Erasing a mark without increasing any loss

For uniformity r and any base demand, suppose a has a mark and k colors
meet the pair (every member of each contains a or b). Remove t positive
marks at a and t colors, where t ≤ min(k,e(a)). A sufficient condition
is that **on every b-only set the demand left after the other colors
is at most k−t**. Sort uses as in the proof and delete the first t colors.
An a-only set loses at most t uses and its demand drops by t. A b-only
set keeps at least min(x,k−t) uses. Both-endpoint sets lose at most t
and outer sets lose none. Hence each individual loss weakly decreases.
This even preserves a prescribed list of allowed losses.

In particular, for base one and all marks on a, **two colors sharing
any pair through a suffice to remove one mark**. In a counterexample
of least positive mass with no unmarked improvement at that order,
such a pair cannot occur. At order ten the [unmarked theorem](six.md)
supplies that premise. More generally a minimal-mass improvement at a
fixed order with a marked must have k at most the maximum b-only demand
for every b. The residual condition can improve this using actual incidences.
A single shared color need not suffice for this operation. If it alone
covers a demand-one b-only set, deleting it loses that set.

Run `python3 -B layers.py`. It checks 15,392 instances by enumerating
all service patterns on every labeled 2-by-2 graph for k from one to
three and demands zero through k+1, then computes both marked prices.
The unresolved question is whether the allocation across distinct
eligibility sets can exclude the remaining [first failures](six.md#what-remains-at-higher-orders).

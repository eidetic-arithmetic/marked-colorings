# Arithmetic of common realization

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Exact decoding

Trim to exact demands. A name is a binary word on sites indicating
its entire support. Record the number $M(U)$ of words containing all
sites of $U$ for $1\le |U|\le k$. Singles are demands, disjoint
pairs have entry zero. Empty words can be discarded.

The common correction in [Eidetic invention §4](../../../ops/repo-map-2026-12/program-census/eidetic-invention.md#4-when-the-operation-belongs-only-to-what-you-see)
and the shared intermediate choice in [One Apparatus](../../tensor-galois/one-apparatus/One-Apparatus.tex)
motivate keeping one integer multiset through every restriction.
The numerical input is the [binary trade minimum](../../../papers/07-Fourier-Norm-Spectra/paper.tex).

At a site $S$ of current demand $0<d<2^{k-1}$ the record determines
all $d$ words there. Restrict to words containing $S$ and remove that
coordinate. Their moments through degree $k-1$, including the constant,
are given. Distinct multisets agreeing through degree $t$ each have
size at least $2^t$. Cancel common words. At degree zero this is clear.
Otherwise split on a coordinate distinguishing surviving words. Both
slices are nonzero signed differences annihilating moments through
degree $t-1$, by multiplication by the coordinate and its complement.
Induct. The two parities on $t+1$ bits give equality.

Add coordinates successively, trying every split of each current
multiplicity between zero and one. On each prefix the same uniqueness
holds. Reject if no split fits. Reinsert $S$, check intersection and
subtract each recovered word from **every** recorded subset of its
support. Reject negative entries, inconsistent zero singles or excess
cost. Repeat. Each step reverses by adding the same words back.
For original demands $D$, remaining demands $r$ and recovered words
$F$ counted with multiplicity we have on every ground $V$
$$
 \sum_{S\subseteq V}(D(S)-r(S))=\sum_F |F\cap\binom V5|.
$$
The same law holds on tuples by replacing counts by joint incidence.
The words cannot be rearranged separately on each ground.

At $k=4$ this verifies the entire [minimum-mass problem](one-double.md)
since demands are at most seven. Existence of an integral degree-four
record passing the test at the saving price is equivalent to existence
of a saving. Finding that record remains a search problem.

## Three observations

For $z$ units and $N=n-z\ge8$ ordinary points peel at $k=3$.
Remaining positive sites have at least three marks. The recovered
words cover the ordinary points with any two marks retained. By the
[four-mark theorem](four-marks.md#theorem) they number at least $N-4$.
The budget $N+2z-9$ leaves at most $2z-5$ words.

For six units this is seven. Disjoint remaining sites would need
eight distinct remaining words. Thus the remaining sites intersect
and their exact completion price is $\max r$ (zero for no sites).
Use nested supports $\{S:r(S)\ge i\}$. In a first failure with $q$
recovered words, $q+\max r=N+3$, since a second saving would survive
deleting an ordinary point. Hence $q\ge N-3$. The replacement may
change unused observations. To verify the exact record instead,
pad to seven with empty words and decode directly by degree three.

## The remaining graph and a price for odd cycles

Keep one vertex for each positive residual site, with two vertices
adjacent for disjoint sites. The exact residual price is the minimum
number of independent sets covering these demands, counting copies.
For the original first failure it equals $B=b-q$ where $b=n-9+W$,
because any cheaper completion survives one ordinary deletion.
This statement uses only the extracted supports, not any unused
higher observations. If the graph is bipartite its price is exactly
the largest vertex demand or edge demand sum, whichever is larger.
Use initial segments of the palette on one part and terminal segments
on the other. This includes disconnected graphs.

On any simple cycle of length $2l+1$ every name serves at most $l$
vertices. Thus
$$
 \sum_{S\text{ on cycle}}(r(S)-4)\le (B-8)l-4.
$$
In the seven-unit case with $N\ge8$ we have $B\le9$. No triangle,
pentagon or heptagon survives. A nine-cycle requires $B=9$, $q=N-4$
and every demand on it exactly four. Then **every** pair of marks
with the ordinary ground sees every extracted name: the restriction
costs $N-4$ and contains none of the residual sites. Each of the nine
residual names occurs four times on the cycle. In fact these nine
palettes are unique up to renaming. Each name misses both endpoints
of exactly one edge since it occupies four independent vertices.
Conversely every edge has exactly one missing name since it sees
eight distinct names. The missed edge fixes the alternating pattern
on the other seven vertices.

For eight units $B\le11$. A pentagon requires $B\ge10$ and total
excess at most two. At ten the same missed-edge proof gives two
names per edge, with all demands four. At order 27 this branch
requires at most $27-8+16-9-10=16$ extracted names.
In general on an edge with endpoints $S,T$ and remaining palette
of size $B$, every other vertex adjacent to $S$ draws at most
$B-r(S)-r(T)$ names outside the palette of $T$. Along an even
walk of length $2h$, the last palette has at most $h(B-8)$ names
outside the first by telescoping. This controls actual shared names
even where the graph is not bipartite.

For one double, retain any two **unit** marks with the ordinary
ground when $N\ge8$. The same lower price $N-4$ applies and
$B\le2z-4$. In particular at five marks with a double $B\le6$,
and at six with a double $B\le8$, so the latter always has bipartite
remainder. The cycle and walk arguments do not require a lower
bound on $N$ if the corresponding bound on $B$ is known directly.

## Exact search and the first lost information

[Replay](common_realization.py) with Python 3 and assertions enabled.
The decoder treats omitted entries as zero. The completion routine
takes the residual demands, not a prescribed residual moment record.
It branches on old compatible names and the number of new names.
Unused names can always be renamed to the next consecutive indices.
Induction therefore gives both directions of the search. For a
standalone decision procedure enumerate the joint entries between
zero and the smallest participating demand, check the singles and
disjoint pairs, decode, then test completion. A successful completion
proves existence even if it changes unused joint entries. This
enumeration is far too large for a direct full replay.

The 3,060 multisets of four nonempty words on four mutually
intersecting sites all decode correctly. The odd and nonempty even
subsets of four sites give eight versus seven words agreeing through
degree three. For a separate comparison keep complementary marked
triples and demand four at each. Use ordinary edges 78 and 79, then
78 and 9,10. Identical mark traces and demands cost four and eight.
These are local tests, not whole-ground examples.

The unresolved inverse question is which extracted systems can meet
the lower layers while leaving such a cheap graph. At seven units,
forcing a short odd cycle suffices. At six, it suffices to force just
one disjoint pair **after** extraction, or to exceed the remaining
budget at a single site. These tests must hold for every possible
extraction to exclude a first failure.

## Two disjoint large deletion palettes

Let $N\ge19$ ordinary points carry a single-demand coloring, extended
to all sites with one or two of three fixed unit marks at demands
two and three. Suppose only $N-3$ names are used in total. For an
ordinary set $A$ let $P(A)$ be the names chosen on ordinary sites
avoiding $A$. Write $p=N-8$. Then **there are two disjoint ordinary
pairs $E,F$ with both lists larger than $p+1$**. No top sites with
three marks are required.

Call such pairs bad. Suppose they intersect pairwise. They lie in a
star or a triangle: two meeting edges force every edge avoiding their
common point to complete their triangle, after which no fourth edge
is possible. Each bad edge contributes excess at most four since
the palette has $p+5$ names. Every ordinary triple has list size
at most $p+2$ by its extension by two marks. Every four-set contains
a good pair and hence has list size at most $p+1$.

Off a point incident to at most one bad edge,
[sparse growth](sparse-growth.md#theorem) on $N-1$ points gives
at most $N-6$ names, since the excess over $(N-1)-6$ summed over
further deletions is at most four. At a triangle vertex the excess
is at most eight, at most $(N-1)-10$, so the
[second palette estimate](three-traces.md#two-palette-estimates)
gives at most $N-5$. In the star case the center itself has bound
$N-3$ by the budget. Consequently the total singleton excess over
$N-6$ is at most three in either case. Another application of sparse
growth gives $|P(\varnothing)|\le N-5=p+3$.

Use the [three-mark proof](three-marks.md#what-is-needed-from-the-marked-sites)
with its extra comparison symbol. The inclusion of a single-mark
column in the complement of a disjoint two-mark column and the
equality rule (1) there need no top sites. Thus tight four-pairs
still have the prescribed signs, disjoint four and three sides
cannot have equal lists of size $p+1$ or greater, and equal triples
at $p+1$ cannot extend to a tight pair. For clarity the last claim
uses only the equality itself: a tight extension forces the extra
name into every column on both sides.

Check the [dual cells](three-marks.md#one-extra-symbol) when the
ordinary lists agree, as unequal lists give cones.

* Sizes eight and seven work unchanged by the four-set bound and
  sign rule. At size six a four-set or one of the two triples has
  a good internal pair (two disjoint bad triangles are impossible).
  Thus the common size is at most $p+1$, with the same exclusion of
  both signs at equality as in that proof.
* At size five some side contains a good pair: otherwise a triangle
  and a disjoint edge would both be bad, or a four-set would have
  no good pair. The size including the symbol is at most $p+2$.
* At size four a triple gives at most $p+2$ ordinary names, and
  for two pairs at least one is good. At size at most three the
  whole ordinary palette plus the symbol has size at most $p+4$.

Each of these last bounds including the symbol is strictly below
$N$ minus the face size. The same opposite fillings and alternating
count give the contradiction. In particular arbitrarily many
payments at a bad pair can be missing, up to the entire demand.

## Application to the extracted words

At six units with $N\ge19$, **at least $N-2$ words must be
extracted**, so at most five remain. Otherwise pad the extracted
names to $N-3$. All sites with at most two marks are fully covered.
Take the two bad pairs above. For every marked triple $T$, $T+E$
has fewer than four available extracted names by avoidance of $P(E)$.
Hence it is residual, and its remaining demand is exactly four by
peeling. The same holds at $F$. Take complementary triples. This
gives disjoint residual sites, impossible with at most seven names.

Thus at orders 25, 26 and 27 the branch with six residual payments
is excluded. At 27 this raises the minimum extracted count to 19.
This is a statement about the iterative extraction, not about the
number of names seen initially on sites with at most two marks.
It also excludes a facet carrying only residual names.

For seven and eight units with $N\ge19$, if $q\le N-3$ the same
argument gives two complete copies of the marked triples at $E,F$
with demand four entirely residual. At seven units and $q=N-3$
there are exactly eight names left. On opposite copies, disjoint
triples must receive complementary palettes. Any two triples on
one copy differing by one exchange have a common disjoint triple
on the other copy. Thus each copy uses a single fixed four-name
palette. The two palettes are disjoint. This does not by itself
exclude either larger support.

## Five residual payments force the entire facet palette at 27

Take six units at 27 with five residual names. Replace them by
five copies of the whole positive residual family. All its members
have at least three marks and it is intersecting. The result is
again a first failure. The following assertions concern this cover,
including the original extracted words.

For **every** omitted mark $y$, the facet $T$ of other marks has
remaining demand five. Otherwise erase $y$'s weight and one copy.
At sites containing $y$ the decreased demand pays for the removal.
At three marks the total demand is only four, so four surviving
copies suffice wherever the erased one served. Off $y$, only
four-mark sites can now be short. This contradicts
[erasure on 21 ordinary points](Rainbow-Joint.md#erased-centers-on-21-ordinary-points)
with no additions.

Moreover **every name absent on ordinary sites must serve $T$**.
If one does not, use the same erasure, then give that name to $T$
and drop its members disjoint from $T$. They all contain $y$
and have just one mark, so no erased copy was used there.
The drops are paid for by the demand decrease. The sole addition
has five retained marks and is unrestricted by the erasure theorem.
We have again produced the forbidden erasure.

Each facet therefore has five copies and exactly one extracted name.
This sixth name is the same on every facet since it is absent on
ordinary sites. There are exactly eighteen names serving ordinary
sites, and the common six serve no site with just one mark by
disjointness from the opposite facet. These conclusions hold also
for the original exact trimming: all five residual names were needed
at every facet. In particular repetitions of pure HM exceptions are
not needed to force this overlap.

### A further common-witness requirement

Each of the eighteen ordinary names has an ordinary site private
among those names even after enlarging the extracted families
arbitrarily within intersection. To see this, if one can be dropped
from all ordinary sites without loss, do so. If it already serves
a facet it could not have served any ordinary site. Hence the
previous erasure with a facet addition applies directly to this
modified cover. The ordinary site witnessing privacy may depend on
the enlargement. In particular the eighteen names cannot be
replaced on the ordinary ground by any seventeen of their maximal
extensions while keeping their original mixed memberships.

The common facet conclusion alone does not supply a marked HM class.
The [marked-center certificate](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27)
also uses restrictions on the two-mark layer. In the original
trimming at most one of the six common names can be used anywhere
on that layer, since five are residual.

## Exclusion of five residual payments at 27

In fact the preceding branch is impossible. Count only layers with
zero, one or two marks. Their total demand is
$$
 \binom{21}5+12\binom{21}4+45\binom{21}3=152019.
$$
The five residual names contribute nothing. Of the other nineteen,
eighteen have ordinary members and the last serves only the two-mark
layer among these layers. Enlarge the eighteen to maximal classes,
keeping their original members. They are nonstars by first failure
and minimum mass.

On $m$ ordinary points and six marks an intersecting family serves
at most
$$
 \max(15\binom{m-1}2,5\binom m3)
$$
two-mark sites for $m=10,21$. Indeed use a random permutation of
each ground. For 21 take three disjoint ordinary triples and three
disjoint marked pairs, matching them to form three pairwise disjoint
uniform sites. For ten use the same three-site argument. Each class
occupies at most one, giving $5\binom m3$ in both cases. Thus the
nineteenth name pays at most 6650 initially and any name pays at
most 600 at ten.

Each of the eighteen has size at most 8966 by Hilton–Milner. Above
6879 it has a center with at most 23 exceptions by
[the diversity bound](heavy.md#two-four-sets-suffice-above-triangle-size),
since triangle size is 6348. All exceptions share four points.
Indeed two meeting in at most three bound the size by
$$
 \binom{26}4-2\binom{21}4+\binom{19}4+23=6879
$$
by counting center sets avoiding either. If all distinct exceptions
meet in four but there is no common four, two with their common
four and a third missing part of it lie in the same six-set:
the third needs both outside points. Inclusion-exclusion on these
three gives at most
$\binom{26}4-3\binom{21}4+2\binom{20}4+23=6708$.
A marked center is impossible since an ordinary member would be
an exception and the common four would be ordinary, contrary to
[the four-leaf exclusion](Rainbow-Joint.md#four-ordinary-leaves-at-27).

There must consequently be eleven such ordinary-centered classes:
$$
 10(8966)+8(6879)+6650=151342<152019.
$$
Delete their centers, padding arbitrarily to eleven ordinary points
deleted. On ten ordinary points the two-mark demand alone is
$45\binom{10}3=5400$. The eleven selected classes can pay only
through exceptions and eight other names remain available. But
$$
 11(23)+8(600)=5053<5400.
$$
Thus **at least twenty names are extracted** at 27 with six units.
The only possible nonempty remainder costs exactly four.

## Twenty colors cannot carry the lower layers at 27

In any minimum-mass first failure with six units at 27, **at least
21 names occur on the sites with at most two marks**, in every
trimming. In particular the degree-three extraction has empty
remainder: it recovers the whole coloring. An empty remainder is
still an open branch, not a contradiction.

Suppose twenty names suffice there, padding from the cover. Enlarge
their families to maximality in the original cover. Count only those
three layers, pricing ordinary sites at 91/100 and others at one.
The weighted demand is 150187.59. We count contributions clipped
at demand. Run [remainder27.py](remainder27.py) for the small integer
comparisons below.

### Prices before deletion

Call a class large if it exceeds 6348 in total size. At a maximum
degree point it has at most 23 exceptions by the diversity bound
above. Fix this center. If ordinary, charge at most 8553. Indeed
fix one exception containing $a$ ordinary points. Through the center
the count on layer $i=0,1,2$ is bounded by
$$
 \binom6i\binom{20}{4-i}-\binom{1+a}i\binom{20-a}{4-i}.
$$
With just one exception the largest weighted bill including it
is at most 8552.80. With at least two exceptions the unweighted
bound is $14950-2(5985)+\binom{20}4+23=7848$.

For a large marked-centered class there are at least two exceptions
by the [marked HM exclusion](Fourteen-Columns.md#the-marked-hm-branch-at-six-units-is-impossible-at-27)
and the [preferred choice](ordinary-paths.md#a-choice-at-six-marks).
For a forbidden set with $i$ ordinary points and $h$ other marks,
the through-center count avoiding it on the lower layers is
$$
 D(i,h)=\binom{21-i}4+(5-h)\binom{21-i}3.
$$
For every two exceptions subtract both avoidance counts from
$D(0,0)$, add back avoidance of the union and allow 23 exceptions.
If the intersection contains four ordinary points, first check
whether every exception contains these four, which is
[impossible](Rainbow-Joint.md#four-ordinary-leaves-at-27).
Otherwise we explain below how to handle this pair.

For all pairs other than the four-ordinary intersection the checker
finds that exceeding 6348 requires intersection in three ordinary
points and one mark, and that the bill is at most 6518.
Here the two possible ordinary sizes are $(3,4)$ and $(4,4)$.
To justify this even with the skipped pairs, if any two meet in
at most three use them. Otherwise all meet in four. Either there
is a common four, or three lie in a six-set with distinct omitted
points as above. In that last case let $i$ be the ordinary size of the union,
$a$ the number of ordinary omissions. Inclusion-exclusion gives
$$
 D(0,0)-aD(i-1,6-i)-(3-a)D(i,5-i)+2D(i,6-i)+23
 \le6348,
$$
omitting zero terms. The checker covers all feasible $i,a$.
Thus exceeding 6348 requires a common four with three ordinary leaves.

By [unit columns](unit-columns.md#six-marks) these exceptional bills
occur at at most two marked centers. At each center charge the first
two such classes at most 6518 each. Every further one contributes
at most 6348 after clipping. Indeed a one-mark site through the
center meeting each of the three ordinary leaf triples belongs to
all three by maximality and is already paid twice. For disjoint triples there are at
least $27\cdot12$ such sites: choose one
point from each and one outside. If two triples overlap, fixing
a point in their intersection and one distinct point of the third
already gives $\binom{19}2=171>6518-6348$ sites, which suffices
even without the stronger bound.

Consequently at least eleven of the twenty are large with ordinary
centers, since
$$
 10(8553)+4(6518)+6(6348)<150187.59.
$$
If exactly eleven, at most two of them have more than one exception:
$$
 8(8553)+3(7848)+4(6518)+5(6348)<150187.59.
$$

### Restriction and shared cost

With twelve or more, delete twelve ordinary centers, padding as
needed. At nine ordinary points the two-mark capacity is 420 per
name by the same three disjoint sites. Thus
$12(23)+8(420)<45\binom93$, impossible.

With eleven, delete their centers and pad to eleven deletions.
At most $9+2(23)=55$ memberships survive from them. At least two
of the other nine classes serve ordinary sites, since one serves
at most 126 of the 252 complementary five-sets on ten points.

Such a class serves at most **550** two-mark sites. Pair the six
marks into three edges. The three families of ordinary triples
used with those edges are pairwise cross-intersecting. If just one
is nonempty it has size at most 110 by avoiding triples disjoint
from the ordinary member. Otherwise write their sizes $a\ge b\ge c$
with $b>0$. The complements of the middle family are $b$ seven-sets.
Their triple shadow has size at least $s(b)$ by Kruskal–Katona,
so $b\le a\le120-s(b)$. The checker expands $b$ in binomial order
seven and lowers each bottom index by four. For every feasible $b$,
$120-s(b)+2b\le108$. Thus the three families total at most 110.
Average over pairings, each edge occurring with probability one fifth.

Finally $55+7(600)+2(550)<5400$, a contradiction. This simultaneous
restriction uses the same surviving families for ordinary coverage
and for the two-mark bound.

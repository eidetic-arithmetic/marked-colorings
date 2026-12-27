# Five missing incidences at every fold, without SAT

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take $n\ge8$, positive integer $q$, $0\le r<4$ and arbitrary nonnegative integral point marks $e_i$. Put $E=\sum e_i$, $b=qn+E-7$ and
$$h(b)=\max(5,12-b).$$
From the demand $4q-r+e(S)$ on the four-sets remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum number of intersecting classes is still
$$qn-2r+E.$$

The proof below replaces all Boolean refutations for the uniform and affine prices. It uses the written combinatorial lemmas linked below and the small integer calculation [four.py](four.py). The stronger losses supported on entire pair stars in the old proof are separate results.

## Reduction

The upper bound uses Stahl's ordinary construction and full stars. Add $q-1$ to all marks and reduce the base demand to $4-r$. Each descent removes two names and reduces every positive list by one. Lists losing neither drop their least element if nonempty. Those losing both add the least remaining name outside their old list. A neighbor holding that name lost neither and drops it. There is room for the replacement because one can pad the palette to one below the asserted price and trim to exact demands. Indeed at each step with current base $d$ this palette has $b+2(d-1)$ names versus maximum list length at most $d+\sum_i(e_i+q-1)$, a strict gap for $d\ge2,n\ge9$. The operation commutes with clipping. At eight points use complementary pairs directly, since fewer than 35 incidences leave some pair intact.

It thus suffices to exclude $b=n+E-7$ classes at base one, now writing $e$ for the updated marks. Induct on $b$ for $n\ge9$. At nine points Erdős–Ko–Rado leaves a deficit of $126-2\cdot56=14>h(b)$. A star can be discarded by consuming a unit at its center, or by deleting the center from the ground set if unmarked. The new parameter is $b-1$. **For $b\le7$ the same applies to a Hilton–Milner class**, since discarding its one exception costs at most one more incidence and $h(b-1)=h(b)+1$. In either operation keep the other classes unchanged apart from restriction. This is the reason for the variable tolerance.

## Cycles and losses

A linear forest of at most five edges can be extended to put an edge inside a given four-set. Reuse an edge if available. Otherwise if fewer than two points are available as endpoints, at least three internal vertices in the set require six crossing edges. If two available points are ends of the same path and the other two are internal, again at least six edges cross. In the remaining cases two available points from different components can be joined. Consequently one can prescribe up to two pairs, then triples, then four-sets, at most six prescriptions total with at most three pairs and triples combined. For a triple after two edges, reuse an edge or avoid closing a two-edge path, avoiding its middle vertex if present. Complete the forest to a cycle. Seven prescriptions also work if at most one is a pair and all others are four-sets. Reserve the last four-set and choose the first four-set's edge entirely inside or entirely outside the reserved set by pigeonhole. With at most one prior edge this is possible, and the six-crossing-edge obstruction at the last step is gone.

Use also the [matching completion lemma](../stahl-four/matching.tex) and its [finite check](../stahl-four/verify_matching.py). On ten points fifteen arbitrary losses and on eleven points ten arbitrary losses still admit an intact stable Kneser graph. On eleven points we may instead prescribe a pair and avoid seven additional four-sets. Extend the pair to five pairs and one singleton uniformly. Each forbidden four-set survives with probability zero, $56/84$ or $48/126$ according as it uses two, one or zero prescribed endpoints. These ratios count partial transversals of the four remaining pairs and singleton. At most four survive for some choice, so the same completion check applies. This proves the unmarked case by Schrijver's theorem, using the seven-prescription argument from twelve points onwards.

### Five arbitrary four-sets after three short prescriptions

**Every linear forest with three edges extends to a cycle meeting five more four-set prescriptions.** This supplies the eight-step case of the calculation, since at most two of the three short prescriptions are pairs. A reused edge among the short prescriptions leaves at most two initial edges and the seven-step argument applies.

Call a four-set hard if all three existing edges cross its cut. If two are not hard, leave them to the end and make the first new edge avoid crossing the final cut. This is possible by the [cut lemma](five.md#a-general-cycle-lemma) with three previous edges. The last two cuts have at most $2+3$ and $2+4-1$ crossings when processed. Discard duplicates and already met prescriptions. With at most four remaining, the same first-edge reservation suffices.

For four or five distinct hard sets use [cycle_five.py](cycle_five.py). There are three shapes for the starting forest, ignoring isolated vertices. Sort hard sets by their intersection with the nonisolated vertices in the order of **forms**. These intersections meet each edge in exactly one endpoint. Introduce all remaining points in order of first appearance. The generator chooses every subset of already introduced extra points of the required size and adds consecutive new labels. Thus every case is represented, even if the abstract labels use more points than available in a specific application.

The recursion keeps the hard sets still unmet and a flag for a possible fifth, nonhard set. It may append an edge inside a hard set if degrees permit and the endpoints lie in distinct components. Alternatively it may postpone a hard set to the end when its current crossings plus all other remaining steps are at most five. Six total edges including pending steps always suffice. With a nonhard set, six edges excluding that set also suffice because at most three edges beyond the initial forest can cross its cut before processing it last. The search never needs the identity of that set. Every success therefore gives an extension using only vertices actually present in the prescriptions, followed by completion of the paths to a cycle.

## How many classes are outside Hilton–Milner families?

Write $c$ for a guaranteed number. For $b\le7$ take $c=b$. For $8\le b\le26$ take respectively $5,4,3,2$ with upper endpoints $9,13,21,26$. Here $h=5$. To see this keep $j=c-1$ arbitrary classes and suppose the other $H=b-j$ are HM-contained. Enlarge them and subtract marks from center multiplicities. The sorted differences $d_i$ sum to $n-7-j$. Each eight-set has sum at least $2-j$ by the 35 complementary pairs, since $H+5<35$. Thus $d_9\le0$, as otherwise the total is too large.

* For $j=1$ this is impossible. For $j=2$ the first nine entries vanish. Two arbitrary families there leave at least 25 holes by the [union lemma](../stahl-four/three_families.tex), exceeding $H+5\le24$.
* For $j=3$, if $d_{10}\le0$, use ten points with $H+5\le15$ holes. Otherwise the first nine sum to at most $-1$ and require at least $126+56>3\cdot53+15$ incidences before losses if all three are nonstars, by Hilton–Milner. A star at the required mark leaves two families with at most 15 holes, already excluded. A star elsewhere leaves eight points with one mark and two classes, impossible by the 35 complementary pairs.
* For $j=4$ the [five-class proof](../stahl-four/matching.tex) applies with $H+5\le10$ total losses. In detail, $d_{11}\le0$ contradicts matching completion. If $d_{10}>0$ the first nine sum to at most $-2$ and require $238>4\cdot56+10$. Otherwise the first ten require a mark in addition to ordinary coverage. A star or HM class among the four there consumes the mark and leaves three classes with at most eleven holes, or restricts to nine points requiring $182>3\cdot56+11$. Without either type the bound is $4\cdot70+10<294$.

Only $n\ge11$ needs these latter cases, by the capacity test below (at ten points the preliminary HM bound gives $b<10$).

## Finite calculation

Use $A=\binom{n-1}3$, $M=A-\binom{n-5}3+1$, $g=\binom{n-6}2-1$. After star reduction the necessary inequality is
$$bM-cg+h(b)\ge\binom n4+EA$$
by the [Han–Kohayakawa bound](../stahl-four/structural.tex). The preliminary test with $c=0$ terminates because $A>M$ and $h$ is nonincreasing. At $n\ge33$ even $E=1$ fails this preliminary test by positive forward differences through degree four at 33. For smaller orders the preliminary test gives $b\le26$. With $c$ included only $11\le n\le31$ and $1\le E\le3$ remain.

For each surviving weight first try the [pair prices](../stahl-four/pair-prices.tex) for every possible support size. Recompute with the above $c$ and require the strict margin to exceed $100h$, as each missing incidence discharges at most 100. Only orders at least thirteen use this step.

For the remaining rows use the [two counts](../stahl-four/core.tex) with exactly these changes.

1. Extend the pair profile to eleven and twelve points. The bounds for zero and one pair use [Frankl–Wang](../stahl-four/pair_transversals.tex) and [Frankl's cross-intersection theorem](../stahl-four/twelve-one-mark.tex) within their stated ranges. At two pairs take $N=n-3$ and allowance $\max(3N+1,4N-9)$. In the graph proof in [pair-prices.tex](../stahl-four/pair-prices.tex) the high-degree cases cost at most $3N$ for $N\ge8$. With maximum degree three, two disjoint edges leave $4N-12$ triples, a third removes at least $\min(N-4,2(N-6))=N-4$ or more, and there are at most nine edges. The triangle and two-edge cases fit directly.
2. Start with $h$ losses, subtract them from initial demand and include them in both counts, even after restoration. Permit at most $b-c$ type-four classes initially. Include all supports, even weight three concentrated on one point. The cycle restrictions after class deletions remain valid. At most $E$ pair or triple prescriptions arise, with at most two pairs. The code checks $E+h\le8$ except for one mark at eleven or twelve, handled by the prescribed-pair arguments above.
   For seven prescriptions with at most three short sets, first handle the short sets as above. The first four-set then has at most three prior edges. By the [cut lemma](five.md#a-general-cycle-lemma) it can avoid crossing the last four-set, so at most five edges cross the final cut. This also works if an earlier step is skipped.
3. At three distinct remaining marks both $(3,0)$ and $(4,1)$ stars meet every mark by a crossing pair, since the center must be unmarked. Count both types in the convex excess bound.
4. At thirteen through sixteen respectively 11, 23, 22 and 4 profiles require restoration. All have two original unit marks with a three-leaf class deleted. Concentrated weight two stops before deletion. Enumerate the roles in the restoration table with the original $h$ losses. None survive.

5. Seven more profiles leave one mark. For these apply the [pinned price bound](radius-core.md#retaining-an-independent-set-in-the-price-calculation) on the unmarked points. Omitting the centers of the projected pair stars, using two centers per triangle, gives the prescribed independent set. Subtract twice the number of triples on unmarked points from the available capacity for the demand through the last mark, and subtract the convex crossing excess. This step uses only the pair graph and does not rely on the order-19 reduction.

The [replay](four.txt) includes every order and weight passing the refined capacity test. The inputs are independent of the eleven-point CNFs, the stability calculation at twelve, and the four-test reduction. In particular the only cycle enumeration is over completions of a fixed matching. This proves the theorem.

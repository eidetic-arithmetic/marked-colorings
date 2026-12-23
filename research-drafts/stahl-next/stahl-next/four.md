# Three missing incidences at every fold, without SAT

## Theorem

Take $n\ge8$, positive integer $q$, $0\le r<4$ and arbitrary nonnegative integral point marks $e_i$. Put $E=\sum e_i$, $b=qn+E-7$ and
$$h(b)=\max(3,12-b).$$
From the demand $4q-r+e(S)$ on the four-sets remove any multiset of at most $h(b)$ incidences, clipping at zero. The minimum number of intersecting classes is still
$$qn-2r+E.$$

The proof below replaces all Boolean refutations for the uniform and affine prices. It uses the written combinatorial lemmas linked below and the small integer calculation [four.py](four.py). The stronger losses supported on entire pair stars in the old proof are separate results.

## Reduction

The upper bound uses Stahl's ordinary construction and full stars. Add $q-1$ to all marks and reduce the base demand to $4-r$. Each descent removes two names and reduces every positive list by one. Lists losing neither drop their least element if nonempty. Those losing both add the least remaining name outside their old list. A neighbor holding that name lost neither and drops it. There is room for the replacement because one can pad the palette to one below the asserted price and trim to exact demands. Indeed at each step with current base $d$ this palette has $b+2(d-1)$ names versus maximum list length at most $d+\sum_i(e_i+q-1)$, a strict gap for $d\ge2,n\ge9$. The operation commutes with clipping. At eight points use complementary pairs directly, since fewer than 35 incidences leave some pair intact.

It thus suffices to exclude $b=n+E-7$ classes at base one, now writing $e$ for the updated marks. Induct on $b$ for $n\ge9$. At nine points Erdős–Ko–Rado leaves a deficit of $126-2\cdot56=14>h(b)$. A star can be discarded by consuming a unit at its center, or by deleting the center from the ground set if unmarked. The new parameter is $b-1$. **For $b\le9$ the same applies to a Hilton–Milner class**, since discarding its one exception costs at most one more incidence and $h(b-1)=h(b)+1$. In either operation keep the other classes unchanged apart from restriction. This is the reason for the variable tolerance.

## Cycles and losses

A linear forest of at most five edges can be extended to put an edge inside a given four-set. Reuse an edge if available. Otherwise if fewer than two points are available as endpoints, at least three internal vertices in the set require six crossing edges. If two available points are ends of the same path and the other two are internal, again at least six edges cross. In the remaining cases two available points from different components can be joined. Consequently one can prescribe up to two pairs, then triples, then four-sets, at most six prescriptions total with at most three pairs and triples combined. For a triple after two edges, reuse an edge or avoid closing a two-edge path, avoiding its middle vertex if present. Complete the forest to a cycle. Seven prescriptions also work if at most one is a pair and all others are four-sets. Reserve the last four-set and choose the first four-set's edge entirely inside or entirely outside the reserved set by pigeonhole. With at most one prior edge this is possible, and the six-crossing-edge obstruction at the last step is gone.

Use also the [matching completion lemma](../stahl-four/matching.tex) and its [finite check](../stahl-four/verify_matching.py). On ten points fifteen arbitrary losses and on eleven points ten arbitrary losses still admit an intact stable Kneser graph. On eleven points we may instead prescribe a pair and avoid seven additional four-sets. Extend the pair to five pairs and one singleton uniformly. Each forbidden four-set survives with probability zero, $56/84$ or $48/126$ according as it uses two, one or zero prescribed endpoints. These ratios count partial transversals of the four remaining pairs and singleton. At most four survive for some choice, so the same completion check applies. This proves the unmarked case by Schrijver's theorem, using the seven-prescription argument from twelve points onwards.

## How many classes are outside Hilton–Milner families?

Write $c$ for a guaranteed number. For $b\le9$ take $c=b$. For $10\le b\le26$ take respectively $5,4,3,2$ with upper endpoints $11,13,23,26$. Here $h=3$. To see this keep $j=c-1$ arbitrary classes and suppose the other $H=b-j$ are HM-contained. Enlarge them and subtract marks from center multiplicities. The sorted differences $d_i$ sum to $n-7-j$. Each eight-set has sum at least $2-j$ by the 35 complementary pairs, since $H+3<35$. Thus $d_9\le0$, as otherwise the total is too large.

* For $j=1$ this is impossible. For $j=2$ the first nine entries vanish. Two arbitrary families there leave at least 25 holes by the [union lemma](../stahl-four/three_families.tex), exceeding $H+3\le24$.
* For $j=3$, if $d_{10}\le0$, use ten points with $H+3\le13$ holes. Otherwise the first nine sum to at most $-1$ and require at least $126+56>3\cdot56+13$ incidences before losses.
* For $j=4$ the [five-class proof](../stahl-four/matching.tex) applies with $H+3\le10$ total losses. In detail, $d_{11}\le0$ contradicts matching completion. If $d_{10}>0$ the first nine sum to at most $-2$ and require $238>4\cdot56+10$. Otherwise the first ten require a mark in addition to ordinary coverage. A star or HM class among the four there consumes the mark and leaves three classes with at most eleven holes, or restricts to nine points requiring $182>3\cdot56+11$. Without either type the bound is $4\cdot70+10<294$.

Only $n\ge11$ needs these latter cases, by the capacity test below (at ten points the preliminary HM bound gives $b<10$).

## Finite calculation

Use $A=\binom{n-1}3$, $M=A-\binom{n-5}3+1$, $g=\binom{n-6}2-1$. After star reduction the necessary inequality is
$$bM-cg+h(b)\ge\binom n4+EA$$
by the [Han–Kohayakawa bound](../stahl-four/structural.tex). The preliminary test with $c=0$ terminates because $A>M$ and $h$ is nonincreasing. At $n\ge33$ even $E=1$ fails this preliminary test by positive forward differences through degree four at 33. For smaller orders the preliminary test gives $b\le26$. With $c$ included only $11\le n\le31$ and $1\le E\le3$ remain.

For each surviving weight first try the [pair prices](../stahl-four/pair-prices.tex) for every possible support size. Recompute with the above $c$ and require the strict margin to exceed $100h$, as each missing incidence discharges at most 100. Only orders at least thirteen use this step.

For the remaining rows use the [two counts](../stahl-four/core.tex) with exactly these changes.

1. Extend the pair profile to eleven and twelve points. The bounds for zero and one pair use [Frankl–Wang](../stahl-four/pair_transversals.tex) and [Frankl's cross-intersection theorem](../stahl-four/twelve-one-mark.tex) within their stated ranges. At two pairs take $N=n-3$ and allowance $\max(3N+1,4N-9)$. In the graph proof in [pair-prices.tex](../stahl-four/pair-prices.tex) the high-degree cases cost at most $3N$ for $N\ge8$. With maximum degree three, two disjoint edges leave $4N-12$ triples, a third removes at least $\min(N-4,2(N-6))=N-4$ or more, and there are at most nine edges. The triangle and two-edge cases fit directly.
2. Start with $h$ losses, subtract them from initial demand and include them in both counts, even after restoration. Permit at most $b-c$ type-four classes initially. Include all supports, even weight three concentrated on one point. The cycle restrictions after class deletions remain valid. At most $E$ pair or triple prescriptions arise, with at most two pairs. The code checks $E+h\le6$ except for one mark at eleven or twelve, handled by the prescribed-pair arguments above.
3. At three distinct remaining marks both $(3,0)$ and $(4,1)$ stars meet every mark by a crossing pair, since the center must be unmarked. Count both types in the convex excess bound.
4. Only eleven profiles at fifteen and one at sixteen require restoration. All have two original unit marks with a three-leaf class deleted. Concentrated weight two stops before deletion. Enumerate the roles in the restoration table with the original $h$ losses. None survive.

The [replay](four.txt) includes every order and weight passing the refined capacity test. The inputs are independent of the eleven-point CNFs, the stability calculation at twelve, and the four-test reduction. In particular the only cycle enumeration is over completions of a fixed matching. This proves the theorem.

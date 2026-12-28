# Extending a mixed geodesic by comparing three rows

**Jason Gray and Nick Etz**

Mathematical investigation, construction and verification assisted by OpenAI models.

[Odd-ground formulation](Two-Spare-Paths.md#a-tight-path-version) · [Monochromatic problem](Odd-Paths.md#the-question-and-five-exchanges) · [Replay](three_row_replay.py)

Call a Johnson geodesic successful if its vertex colors change at most once and mixed if its endpoints have different colors. Every nonconstant two-coloring of the $k$-sets of $n\ge2k+1$ points has a **mixed successful geodesic of length at least $\min(k,6)$**. We give a reduction and two all-dimensional extension rules, followed by the finite part. For a general rank it would be enough to establish the three-row implication below in every dimension. This approach keeps the color data at neighboring sets reached by changing the pairing.

## Three rows and a two-row question

On the $d$-sets of $2d$ points let $A,B,C$ be binary colorings, called rows. Write $\bar X$ for complementation on those points. A cross path takes a Johnson geodesic from $X$ to $\bar X$ and changes row once, at an ordinary vertex visited in both rows. It therefore has $d+1$ steps.

**Propagation question.** If one row has a mixed successful path to a complement, is there a mixed successful cross path? The ordinary starting set and the two rows may be chosen anew.

To see the relevance, choose a longest mixed successful geodesic in the original coloring. One exists by connectedness. Let its length be $d<k$. The endpoints have common points and there are at least two points in neither endpoint. Freeze all common points except one and let the three rows choose this last point or either of two unused points. The ordinary ground consists of the $2d$ exchanged points. A mixed successful cross path would extend the maximum length, since its extra step uses two new points.

Two rows with no mixed successful cross path satisfy **reflection**. A successful path from $X$ to $\bar X$ in $A$, even monochromatic, forces
$$
                    B(\bar X)=A(X),\qquad B(X)=A(\bar X).
$$
Otherwise append the switch at the appropriate end. Opposite endpoint colors then give exactly one change. Hence it would suffice to prove the following two-row statement. If there is no mixed successful cross path and one row has a mixed successful ordinary path to a complement, there is some complementary pair with mixed successful ordinary paths in both rows. Indeed the rows would have opposite colors there by reflection, and a third row could not satisfy reflection with both.

## Transport from the reversed path

Let $X_0,\ldots,X_d$ be a mixed successful path in $A$. Put $Y_t=\bar X_{d-t}$. If $B$ has a monochromatic geodesic from $X_t$ to $Y_t$ for every $t$, propagation holds. For example this applies if $B$ is **any function** of $|X\cap X_d|$. Both sites have count $t$, so one can match departures to arrivals inside $X_0$ and inside $X_d$ separately.

Indeed go from $X_{d-t}$ to $X_t$ in $A$, switch to $B$, and use that monochromatic path. The ordinary lengths sum to $|d-2t|+(d-|d-2t|)=d$. In the absence of a mixed successful cross path this forces $B(X_t)=A(X_{d-t})$ for every $t$. Thus $B$ has a mixed successful path on the original vertices. By reflection from $A$, $B$ and $C$ agree at its ends, so switch to $C$ at the end.

The transport in $B$ may instead cover a prefix $0,\ldots,j$ and that in $C$ a suffix $j,\ldots,d$. Switch at $j$ in the reflected word. Even the two disjoint pieces through $j$ and from $j+1$ suffice when the reflected colors there differ, since either route across the intervening two steps changes exactly once.

A second criterion is that every vertex on the displayed path be a successful start in $A$, allowing monochromatic paths. Reflection copies the whole word to the complemented vertices of both other rows. Switch there at an end. In particular this works for an additive threshold row $A$ with a mixed complementary pair. From any start below threshold perform the nonpositive increments before the positive ones along an arbitrary matching to the complement. From a start at or above threshold perform the nonnegative increments first. This gives success at every start.

## Counting the anchors

Fix disjoint sets $U,V$ of size $d<k$, put $r=k-d$ and $b=n-2d\ge2r+1$. An anchor is an $r$-set $T$ of the remaining points. It is mixed if $U+T,V+T$ have different colors and stuck if it is mixed and every neighboring anchor reverses both colors. A mixed successful path extends unless its anchor is stuck.

At most $1/(b-r+1)$ of the mixed anchors are stuck. Two adjacent stuck anchors would have a common neighbor, obtained by using a third point off their common $(r-1)$-set. It cannot reverse both opposite patterns. Each stuck anchor has $r(b-r)$ mixed neighbors and each neighbor is adjacent to at most $r$ stuck anchors, one per $(r-1)$-subset. Double counting proves the assertion. Thus exceeding that fraction of successes among the mixed pairs forces an extension. At a maximum length below $k$ the successful mixed anchors form a packing, and all their neighbors are mixed and unsuccessful.


## Why the pairing must be allowed to change

In the cube of transversals of one perfect matching, propagation fails in all odd dimensions $d\ge3$. Identify the transversals with bit strings. Let $B=C$ be the complement of parity and $A$ be parity with just the $(d-1)/2$ even nonempty prefixes of the standard chain changed to 1. The chain in $A$ changes once, at the first step.

Between $B,C$ every ordinary step changes color. Between $A,B$ or $A,C$ orient the path starting in $A$. There can be at most one ordinary step after the switch. If there is one, the switch preserves color and the preceding $d-1$ steps must be monochromatic. This part must have color 1, since all zeros are at even sites. It has odd endpoints, since even endpoints would require $(d+1)/2$ changed sites. At an odd endpoint the switch changes color, a contradiction. If there is no ordinary step after the switch, a full monochromatic path in $A$ is impossible by the same count. A preserving switch is possible only at a changed even site and the opposite endpoint in $A$ also has color 1. So the cross path cannot be mixed.

## A finite proof with one full and one empty pair

For $d\le3$ there is a short direct proof on the whole slice. In the absence of mixed successful cross paths, reflection makes $B,C$ agree at the two ends of the path in $A$, with opposite endpoint colors. Neither of these rows has a successful ordinary path between the two ends, by switching to the other at an endpoint. This is impossible through $d=2$. For $d=3$ all paths between those ends in both rows must alternate. Every site lies on one, so both rows use the same parity coloring by count in $X_d$, up to a common color reversal. Start at a site of count 1. To reach its complement, exchange once within $X_d$, once within $X_0$ and once from $X_0$ into $X_d$. Switch rows at an endpoint. This path changes color once.

Here is a stronger restricted proof through $d=5$. Pair each departure of the given mixed path with the point that entered at that step. Use transversals for both endpoints of the new path. At intermediate sites allow at most one pair with both members present, hence at most one missing pair. This gives
$$
                  2^d+d(d-1)2^{d-2}
$$
ordinary sites. Number the pairs in the given order, start at color zero, and by reversal and color interchange identify change position $p$ with $d+1-p$.

For each transversal containing point 0 and each starting row, give every site in every row a reachability variable. Reversal accounts for starts omitting 0. Set the source variable true. Direct ordinary edges to increase distance from the source, and allow switches just out of the source row. Force reachability along an edge out of a reached site when either the current color equals the starting color or the next color equals the current color. Indeed on a successful prefix the former condition means no change has yet occurred. A reached complementary transversal in another row must have the color of the source. An actual counterexample would satisfy all these clauses by assigning reachability along the successful paths.

Run `leancap-run python3 -B three_row_replay.py` with the [rank-five dependencies](Rank-Five-Audit.md#independent-clause-checks). The [generator](three_row_replay.py) writes each input, requests a Glucose proof and checks the entire proof with the [standalone RUP checker](rank-five-audit/rup-check.cpp). Add `--output-dir DIR` to keep the inputs and proofs. Counts from the checked run follow in increasing order of $p$.

| $d$ | Variables | Clauses | Checked additions by position |
|---:|---:|---:|---:|
| 1 | 24 | 74 | 28 |
| 2 | 126 | 789 | 253 |
| 3 | 780 | 9,364 | 2,096 / 2,087 |
| 4 | 4,800 | 89,453 | 11,251 / 11,296 |
| 5 | 28,224 | 715,206 | 47,165 / 47,377 / 47,593 |

Thus a maximum below $\min(k,6)$ is impossible. The extension question on the whole slice remains open in general. The cube example explains why even allowing every ordering and every orientation of a fixed matching loses essential exchanges.

# Nine colors on the two-mark layer alone

25 December 2026 · Follow-up to questions ten-1 and ten-2 in the [conclusion search](Goal-Retrieval.md).

The [four-deletion proof](../research/marked-coloring-costs/stahl-next/Lower-Six.md#every-four-names-cost-at-least-47-on-the-lower-layers) needs a local shortage on ten ordinary points. Its 120-loss argument uses ordinary coverage to find two contributors with restricted two-mark capacity. A question in the retrieval trial asked what happens if we forget ordinary coverage altogether. The following bound survives.

## Theorem

Take six marked points and ten other points. A site consists of a marked pair and an ordinary triple. A color is any intersecting family of sites. One color has capacity exactly 600 at maximum. For any nine colors, writing $k(S)$ for their multiplicity at site $S$,

$$
\sum_S (3-k(S))_+ \ \ge\ 180.
$$

There is no assumption on other layers, maximality, centers in the parent coloring, or minimality of a counterexample. Colors may coincide. We do not claim that 180 is sharp.

## Two local bounds

For one color write $F_e$ for its ordinary triples at the marked pair $e$, and $a_e=|F_e|$. Each $a_e\le120$. On disjoint marked pairs the two triple families are cross-intersecting. If both are nonempty, their sizes sum to at most 86. For three disjoint pairs, if at least two fibers are nonempty, their sizes sum to at most 108.

Here are the numerical details. For the two largest sizes $a\ge b>0$, the $b$ complements of the second family are seven-sets. Their triple shadow is forbidden to the first family. By Kruskal–Katona, if $s(b)$ is the triple shadow of the initial $b$ seven-sets in colex order, then $b\le a\le120-s(b)$. On the feasible integers $1\le b\le120$,

$$
\max (120-s(b)+b)=86,\qquad
\max (120-s(b)+2b)=108.
$$

The [finite check](check_two_mark.py) forms those sets directly. This is the [same shadow argument](../research/marked-coloring-costs/stahl-next/Lower-Six.md#a-sharp-alternative-at-eleven-ordinary-points) used at eleven ordinary points, with seven-set complements here.

Call a color centered if all its positive marked pairs contain a common **mark**. Include empty colors. A centered color covers at most $5\cdot120=600$ sites, attained by the full star of a mark.

**On six marks any other color covers at most 540 sites.** If no fiber exceeds 85, every perfect matching has sum at most 108, including matchings having just one positive pair. Summing over the 15 matchings counts every edge three times and gives $5\cdot108=540$.

Otherwise choose $a_{uv}>85$. Every positive pair meets $uv$ by the 86 bound. Besides $uv$ the only possibilities are $ui,vi$ on the four remaining indices. Both sides have positive entries because the color is not centered.

* Suppose one side has just one positive entry $vi$ of size $b$. For each $j\ne i$, $a_{uj}\le 86-b$ if positive. If $b>85$ all three vanish, leaving at most three fibers. Otherwise the sum, including $uv$ and $ui$, is at most $240+b+3(86-b)\le496$.
* If both sides have at least two positive entries, select two on each side. Pair the selected entries across sides with unequal indices. Of the two bijections at least one avoids equal indices. Each paired sum is at most 86. The four unselected entries contribute at most $4\cdot120$, but this crude estimate can be improved. Pair those remaining two entries on each side by the same unequal-index rule. Each pair now contributes at most 120 even if one fiber is empty. Including $uv$ gives $120+2\cdot86+2\cdot120=532$.

**On five marks any color covers at most 480 sites.** If no fiber exceeds 85, any two disjoint marked pairs have sum at most 86. Averaging over such pairs gives at most $10\cdot86/2=430$ in total. Otherwise choose $uv$ as before. The remaining three indices on each side can be matched across sides by a cyclic shift. Each matched sum is at most 120. Thus the total is at most $4\cdot120$.

## Nine simultaneous choices

For each centered color choose one of its possible marks and enlarge the color to the full star there. This can only decrease deficits. Let $b_i$ count those stars at mark $i$, and let $t$ be the number of other colors. Total demand is $3\cdot15\cdot120=5400$. The capacity bounds charge at least $60t$ missing incidences. In addition, for any pair $ij$ with $b_i+b_j>3$, its $120$ sites each waste at least $b_i+b_j-3$ incidences. These charges add by the identity
$\sum(3-k)_+=5400-\sum k+\sum(k-3)_+$.

If $t\ge3$ we are done. If $t=1$ or $2$ and some pair is overpaid we are also done. For $t=0$, expectation of $b_i+b_j$ over pairs is three. If the total pair excess were at most one, at most one pair could exceed three and that pair could sum to at most four. If the largest count is at most two, nine stars force at least three counts of two. If the largest is at least three, at most one other count can be positive and their sum is at most four. Both cases contradict the assumption, so the waste alone is at least 240.

It remains to put at least seven stars on six marks with all pair sums at most three. The only possibility is $(2,1,1,1,1,1)$ up to permutation, with $t=2$. Indeed a maximum of three forces all others zero, and a maximum of two allows just one two. On the five singly covered marks every pair still needs one incidence at each triple. This costs $10\cdot120$ and the two remaining colors supply at most $2\cdot480$, leaving at least 240. This completes the proof.

## Effect on the deletion argument

The [ten-point comparison](../research/marked-coloring-costs/stahl-next/Lower-Six.md#L112) now has $73+46=119<180$, even counting only two-mark shortages. It allows up to 106 additional losses after the 73 exceptional payments. This alone does not raise 47 globally. For example, the eleven-point bill in that proof has slack $7425-(825+8\cdot725+675+30)=95$ before the loss allowance, and all other restrictions and endpoint prices must be checked together.

## Any four names cost at least 107

Retain **all** the assumptions of [Lower-Six](../research/marked-coloring-costs/stahl-next/Lower-Six.md#every-four-names-cost-at-least-47-on-the-lower-layers). Take a minimum-order, minimum-mass rank-five first failure with six unit marks, $m=n-6$ ordinary points, $16\le n\le27$, using the preferred saving at 27. Use maximal classes, remove any four of the $m+3$ names and count actual missing incidences through the two-mark layer with every surviving membership allowed. The total is at least **107**.

Suppose at most 106 incidences are missing. A restriction can only decrease the inherited deficit. Setting aside colors after deleting their ordinary centers can add at most one further loss per surviving membership of those colors. In particular this argument never assumes that a missing incidence corresponds to a distinct site.

For $11\le m\le20$ apply the [original weighted prices](../research/marked-coloring-costs/stahl-next/Lower-Six.md#the-price-before-restriction) to the $m-1$ survivors. Their clipped weighted demand may be short by at most 10,600 hundredths. The minimum gap in the three tests is 12,160. Hence the same alternatives for the number $j$ of large ordinary-centered classes and the number $r$ of those with multiple exceptions still apply. As in the [original restriction](../research/marked-coloring-costs/stahl-next/Lower-Six.md#closing-the-three-cases), pad the deleted centers to the indicated number of distinct ordinary points.

* For $j\ge m-9$, set aside $m-9$ centered colors. Eight colors on nine ordinary points leave at least 420 two-mark incidences unpaid. Yet $(m-9)(m+2)+106\le348$.
* For $j=m-10$, set aside those $j$ colors. Since $r\le3$, they leave at most $j+3(m+1)\le73$ memberships. The nine remaining colors have at least 180 two-mark deficits by the theorem above, whereas $73+106=179$. The same theorem applies directly at $m=10$ without any restriction or price comparison.
* For $j=m-11$, set aside those $j$ colors. Since $r\le1$, at most $j+m+1\le30$ memberships survive from them. Ten colors must cover at least $462-30-106=326$ ordinary five-sets on eleven points. **At least two colors each contain two distinct ordinary members.** One intersecting class covers at most 231 ordinary sites, by averaging the complementary-pair bound 126 over ten-point subsets. Each ordinary site lies in six of the eleven subsets. If only one class had two or more ordinary sites the total would be at most $231+9=240$.

  Each of these two colors has two-mark capacity at most [675](../research/marked-coloring-costs/stahl-next/Lower-Six.md#a-sharp-alternative-at-eleven-ordinary-points). Of the other eight at most one can be marked Hilton–Milner. The [725 bound](../research/marked-coloring-costs/stahl-next/Lower-Six.md#every-four-names-cost-at-least-47-on-the-lower-layers) therefore gives
  $825+7(725)+2(675)+30+106=7386<7425$.
  This use of a second contributor is needed because the previous one-contributor comparison has gap only 95.

At $m=21$ use the [preferred endpoint prices](../research/marked-coloring-costs/stahl-next/Common-Realization.md#twenty-colors-cannot-carry-the-lower-layers-at-27). The gaps of 49,759 and 40,759 hundredths both exceed 10,600. With at least twelve large ordinary centers one gets $276+106<420$ at nine points. With exactly eleven, at most two have multiple exceptions and $55+106<180$ at ten. This exhausts the orders.

Consequently, after any three deletions with lower-layer deficit $h$, every further name belongs to at least $107-h$ lower sites then at or below demand. This follows by taking the difference of the two deficits, since one color changes each site's shortage by zero or one. This strengthens a necessary condition. It does not exclude a fully decoded realization or establish sharpness.

## Replay

From the repository root run `python3 -B proof-discovery/check_two_mark.py`. It enumerates shadow sizes and star profiles and reuses the original price checker for the stronger allowance. The reductions and original structural bounds are mathematical inputs. Run the [original checker](../research/marked-coloring-costs/stahl-next/four_remainder.py) separately to replay the eleven-point shadow bounds.

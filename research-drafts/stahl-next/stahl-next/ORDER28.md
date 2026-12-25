# Order 28 cannot be the first failure

## Theorem

Assume the rank-five residue-four formula at all smaller admissible orders and all folds of that residue. Then for every positive integer $q$,

$$
\chi_{5q-4}(KG(28,5))=28q-8.
$$

Consequently the joint test for this residue reduces to $\chi_{11}(KG(n,5))=3n-8$ for $16\le n\le27$. This is an induction step. An unconditional evaluation at 28 would require additional information if there is a smaller failure.

The proof uses the order-29 price argument with a new inequality linking local crossing groups to global classes. A class with four ordinary edges can carry them to a marked leaf, but it cannot lend that capacity to an unrelated mark. The inequalities below preserve this distinction even when all local lists are optimized separately.

This note extends the [order-29 proof](twentynine.md) in the private [Stahl directory](https://github.com/Jason1649/Math/tree/7fd39f5b4398d9f755a87bd0787e87df16eb33bc/research/marked-coloring-costs/stahl-next). The archive includes the arithmetic dependencies and selected background notes. Other relative references in those older notes refer to that directory.

## Reduction and conventions

Use the [minimum-mass reduction](heavy.md), the [five-mark exclusion](rainbow-greedy.md), the mass and [weight bounds](one-double.md). A first failure gives maximal nonstar intersecting classes covering each five-set $S$ at least $1+\sum_{i\in S}e_i$ times, with only $b=19+z+d$ classes. Here $z$ points are marked, $d$ of them double, the others units, and $m=28-z$ points are ordinary. The support and weight bounds leave

| Double count | Possible support |
|---|---|
| 0 | 6, 7, 8, 9, 10 |
| 1 | 6, 7, 8 |

A transversal pair meets every member of its class, so maximality forces all its five-set extensions. A pair of ordinary points occurs as a transversal in at most one class, and a unit–ordinary pair in at most two. Indeed otherwise remove those two points and respectively two or three such classes. No surviving site loses a membership and the new budget is exactly the saving budget at 26, contrary to minimality after completing the remaining weights by stars.

Use the usual transversal graph classification. Write $O_{tk}$ or $M_{tk}$ for a star at an ordinary or marked center with $t$ leaves, $k$ of them marked, and $D_k$ for a triangle with $k$ marks. Single crossing pairs are entered at the ordinary end. Let $G$ be the simple union of all ordinary transversal edges, $E=|G|$ counting edges, and $X=\sum_v(\deg_G(v)-6)_+$. Each class has at most five edges, hence $0\le E\le5b$ and $0\le X\le10b$.

Use [the order-30 layer prices](thirty.md), [ordinary graph](thirtyone.md), [three deletion tests and exception capacities](twentynine.md), with the modifications below. All numerators are integers at scale $10^6$. Each inequality bounds a necessary total from below or an individual contribution from above. Thus a requirement strictly exceeding $b$ times the maximum class bill contradicts a saving.

## A local inequality with a global cost

At each unit $y$, gather in each class all ordinary neighbors of $y$ into a single group, omitting empty groups. Let $c_j$ count groups of size $j$, $r=\sum jc_j$ and $s_y$ count ordinary edges in classes supplying a group there. No group is larger than four by one-exception repair. The old bound is $s_y\le4c_1+c_2$.

For every set of unit marks $Y$ we have the stronger aggregate constraint

$$
\boxed{\sum_{y\in Y}(s_y-2c_1(y)-c_2(y))_+
\le \sum_{O_{tk}} k(t-k-2)_+.}
$$

Indeed a marked star has no ordinary edges. A triangle contributes at most one for a group of size two and zero for a singleton. An ordinary star contributes $t-k$ for a singleton at each of its $k$ marked leaves. Allocate two edges per singleton and one per group of size two. The positive part of the sum of the overages is bounded by the sum of their positive parts, giving the claim. Only $O_{41},O_{51},O_{52}$ can pay on the right. The same argument allows arbitrary nonnegative allowances by group size.

For a nonnegative price $H$, lower each unit rebate by $H(s_y-2c_1-c_2)_+$ and raise each ordinary star bill by $Hk(t-k-2)_+$. The aggregate inequality pays for the lowering. We may use only the marks with $r\le m$. This is important for long lists. At fixed list the new breakpoint is $2c_1+c_2$. Between that point, the endpoints, $2r$ and the lower edge bound, the rebate is a maximum of affine functions because the incident gain is a minimum of affine functions on each such interval. Thus its maximum occurs at a tested endpoint. For prescribed coincident singleton pairs use the aligned excess instead, with the same breakpoint. In the final table the price is particularly useful for six units without a split, trace case zero.

## Saturation with the actual number of single hits

A four-set is saturated if it meets at least two groups at the unit. In any further color having no group there, every saturated four-set containing an ordinary edge wastes one membership. Count distinct sets within that color.

For $r\le m$ thin the list to total $R=\min(r,m-6)$ by deleting occurrences successively from a largest group. Any fixed choice works. Thinning only loses saturated sets. Write the resulting sizes in descending order $a_i$. For $0\le D\le\lfloor R/2\rfloor$, fill the capacities $a_i$ in that order with $R-2D$ single hits, giving $b_i$. Use the following lower bound per edge,

$$
w=\min_D\left((m-4)D-\binom{D+1}{2}+\sum_{i<j} b_i b_j\right).
$$

To prove it, move the at most six graph vertices of the further color outside all groups. When exchanging a used vertex in a group with an unused vertex outside, pair the four-sets by that transposition. The one containing the used vertex has at least as much saturation as its partner and at least as much edge incidence. Exchanging the edge indicators cannot increase their scalar product with saturation. Repeat until disjoint.

Now take the actual number $D$ of double hits. Multiplicity at most two gives exactly $R-2D$ single hits. The filled vector majorizes every feasible single-hit vector since each prefix of the sorted latter has sum at most the corresponding sum of capacities and at most the total. It maximizes the sum of squares, hence minimizes the displayed pair sum. We need no feasibility assertion for the minimizing $D$.

For a star with $t$ ordinary edges choose the center, one leaf and two outside points. Among the $M=m-1-t$ outside points at least $MD-\binom{D+1}2$ pairs contain a double hit. Disjointly count pairs of single hits in different groups. Also take the center, two leaves and one double hit. Dividing by $t$ gives coefficient $M+(t-1)/2\ge m-4$ on $D$. For a triangle take exactly two vertices and two outside points. This already gives coefficient $m-3$ per edge, with no duplication.

Use the original groups for excess, the independent-set reserve, and [the incident or repeated-neighbor gain](thirtysix.md). The latter two alternative gains are used only when the original $r\le m-6$. In the disjoint case the $D=0$ trial gives $w\le e_2(a)$, as required there. With $r>m$ set $w=H=0$ locally. The first prefix exceeding $m$ includes the full repeated-pair allowance. The linear excess then grows by $L_{m+1}(j)$ per added size-$j$ group, covering its price and all high slopes by the assertion in units28.py. The low term cannot grow, and the reserve and endpoint gains vanish. This proves the prefix truncation.

## Ordinary star packing

For prices $p_2,\ldots,p_5$ subtract $p_i$ on every ordinary-centered star with $i$ ordinary edges, $2\le i\le5$. At a vertex of degree $j$ these stars use disjoint subsets of its incident edges. Their total discount is at most

$$
F(0)=0,\qquad F(j)=\max\left(F(j-1),\max_{2\le i\le\min(5,j)}(p_i+F(j-i))\right).
$$

Subtract $F(j)$ inside the local degree minimum of the graph lower bound. Triangles receive no star discount. The subtraction is made before minimizing, preserving the dependence on degree.

## Which centers can be deleted together?

For each extra collection below use the [six-type deletion theorem](deletion-prices.md) with the indicated total center weight $K$. Its ordinary part is the first collection of the order-29 argument. In particular a single crossing pair is omitted if its cheaper end is uncertain. For a triangle with an ordinary vertex choose that vertex. A marked addition comprises only marked-centered stars with at least four leaves unless further restricted. The one-exception cap is $15+J$, with $J$ the weight of possible marked Hilton–Milner centers in that collection.

* At seven marks split according to absence or presence of marked Hilton–Milner classes. In their absence add only $M_{40}$, using $K=3,J=0$ by [unit columns](unit-columns.md). In their presence add all eligible marked stars with $K=4,J=2$. There are at most two marked Hilton–Milner centers. With one, [the block lemma](seven-three.md) allows two further units inside its block and one outside. With two, [the two-center lemma](seven-centers.md) allows two further units. A double cannot center a four- or five-leaf class by repair.
* At six marks exclude $M_{40}$ by [the order-28 column theorem](rainbow-columns.md) and $M_{43}$ by [erasure](rainbow-erasure.md). Keep the order-29 exception cases for one double. For six units use [the choice of saving](ordinary-paths.md) and the split cases of [order 30](thirty.md). In case 2 keep the original bounds. In the absence of a marked Hilton–Milner class, $M_{44}$ is excluded by the choice of saving.
* With six units and one split $E_i$, [split traces](split-traces.md) confines all remaining marked four-leaf centers to $i$. Thus the two-element set of potential centers can include $i$, eliminating case 8. In case 3 take $K=1,J=0$. Only $i$ pays the extra group prices, while the other five marks pay the internal-pair slopes. With at least two splits (cases 4–6) no marked four-leaf class remains. Take $K=J=0$.
* With six units and no split in case 7, choose two candidate centers covering the marked four-leaf classes by [unit columns](unit-columns.md), padding if necessary. Apply the extra deletion test twice, each time with the ordinary collection and just one candidate center, $K=1,J=0$. Average the inequalities. Ordinary discounts remain whole and marked discounts are halved, rounding down. Both tests have the same upper bound.

For the pair cutoff at $m=18,19$, write $r$ for the pair-list length. At $r=m$ the shortage lower bound is zero for each fixed-payment count. For zero fixed payments take all points singly hit in the minimization, for one take no doubles, and for two the unhit ground is empty. The excess lower bound is nondecreasing beyond this point by its linear formula with zero shortage. All upper-tail prices are nondecreasing and the low price is already zero. The possible extra overlap discount is at most $15(r-m)$ times its rate and is paid by the checked slope on $r$. The checker permits $e=0$ at the cutoff regardless of the edge interval. This argument uses no assumption $m\ge20$.

## Certificate and replay

Run from the extracted directory with Python 3.12 and assertions enabled.

```sh
python test28.py
python check28.py 4
python five.py
```

The worker count is optional. The new checker uses integer arithmetic independently of the floating-point search. The last command replays the earlier baseline unchanged, so its printed interval still ends at 28. Intersect that baseline with the exclusion proved here. The three computations respectively check small configurations, the new table, and the inherited arithmetic. They do not formally verify the handwritten lemmas.

The first nine integers are $z,d$, exception case, trace case, seven-mark branch (1 absent, 2 present, 0 elsewhere), lower and upper $X$, lower and upper $E$. Trace case 5 imposes no cycle condition and covers all five cases 0–4. The checker takes the union of rectangles separately for every required branch and trace case. Overlaps are harmless.

Number the remaining entries from zero. Entries 0–75 follow order 29. Entries 76–79 are ordinary star discounts, 80–85 the seven-mark deletion prices, 86–91 the split deletion prices, 92–97 the averaged deletion prices, and 98 is reserved at zero. The order-29 variable-length reserve, removal and graph data follow. The final entry is $H$. The arithmetic check uses all admissible local lists, deletion budgets and class types for each row. The table has 936 rows. The smallest surplus is 2,816,376 at scale 1,000,000 for six units, exception case 7, trace case 2, $0\le X\le2$, $E=37$.

## Additional checks and search

The small-ground test enumerates group multisets on four labeled points with multiplicity at most two per point, on grounds of sizes 9 through 14. It compares the formula with actual saturated four-sets for stars and triangles over 1,420,313 configurations. This finite comparison supplements the proof for arbitrary grounds.

Run `python audit28.py` to enumerate every integer value of $s_y$ instead of the breakpoint argument on all 17 rows with $H>0$. The maxima agree. Setting $H=0$ with the other prices unchanged makes 14 of those rows nonpositive. This last experiment measures the role of the inequality in these certificates only. It gives no impossibility result for other choices of prices.

The optional search code needs NumPy and SciPy. For example, from the extracted directory run

```sh
cd search28
PYTHONPATH=.. OPENBLAS_NUM_THREADS=1 python propose.py 6 0 7 0 0 0 0 36 36
```

The arguments are the nine header integers. The generator uses the scratch relaxation with the extra local breakpoint and class charge. It tests the resulting rounded row with the independent verifier. The example gave integer margin 122,849,985. A failed search on a rectangle has no force as a mathematical conclusion. The proof depends only on the stored rows and the verifier.

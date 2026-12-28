# Reconstructing the size-five proof

**Jason Gray and Nick Etz**

Research and verification assisted by OpenAI models.

[Theorem](Stahl-Five.md#theorem) · [Seven original groups](Rank-Five-Replay.md#proof-locations-and-jobs) · [Supplement through sixteen](Rank-Five-Supplement.md#first-failures-through-fifteen) · [Thread guide](README.md)

## Scope and protocol

The input is private main at `6eefe3779`. The argument concerns **all** integer folds, all orders at least ten and arbitrary nonnegative integral point weights. There are three distinct obligations. The written reductions must map every putative counterexample into the tested range. The programs must cover that range, including symmetry reductions. The final integer comparisons, enumerations and propositional refutations must succeed. A transcript documents the last obligation and some of the second. Each use of a restriction below keeps the original names unless an explicit operation changes them.

Use Python 3.12 with assertions, NumPy, `python-sat==1.9.dev27`, Bash and a C++17 compiler. Run these commands here, using the shared resource queue.

```bash
leancap-run bash replay-rank-five.sh
leancap-run bash replay-rank-five-supplement.sh
leancap-run bash replay-rank-five-bridges.sh
```

The [additional upper-order runner](replay-rank-five-bridges.sh) separates the following dependencies.

* `prices` includes the [eleven-vertex graph enumeration](rainbow-greedy.md#replay), the [two direct order-28 comparisons](ORDER28.md#certificate-and-replay), [two-list sizes](Upper-Wedges.md#a-sharp-two-list-inequality) and the 26 [two-erasure tests](Rainbow-Joint.md#erased-centers-on-21-ordinary-points). The last tests have fewer erasures than the 180 in `upper_damage.py`.
* `conflicts` supplies [triangle losses](Triangle-Orders.md#simultaneous-demands), the [rank-four bound](Multiple-Loss.md#the-last-three-savings-cases) and [exterior rank prices](Upper-25-Tradeoff.md#theorem). The original `cores` group calls the [weight-five calculation](Upper-25-Five.md#final-restriction). Importing helper functions from the other modules does not run their distinct maxima at [six](Upper-25-Six.md#deletion-bill), [seven](Upper-25-Seven.md#deleting-centers) or [eight through ten](Upper-25-Balance.md#theorem), including the [triple centers](Upper-25-Mass.md#removing-ordinary-centers).
* `rows` supplies the [unprojected ten-point test](Upper-25-Three-Rows.md#ten-points-and-three-or-four-empty-cores), [marked first column](Five-Lift-Marked.md#replay), [covers](Five-Lift-Cover.md#theorem), [all-weight argument](Eleven-All-Weights.md#optional-finite-checks), [exceptional square](Upper-25-Square.md#finite-check), [palette growth](Upper-25-Palette-Growth.md#core-degree-test) and the earlier [surplus](One-Column-Blocks.md) and [interval](Opposite-Intervals.md#replay) counts. The three projected ten-point instances in the original group do not substitute for the four unprojected ones.

## What descends

Put $b=5q-r$, $q\ge1$, $0\le r\le4$. The target $qn-2r$ drops by two as $b$ drops by one within this block. Given a saving, remove two names, drop the least name on each list missing both and insert the least unused surviving name on each list that lost both. A neighbor of an insertion avoided the two removed names and had to drop the inserted name if it ever held it. Disjoint lists of size $b$ guarantee enough names. Consequently a saving reaches $5q-4$. Applying the same operation to copies of the natural coloring gives the upper bound.

Choose least $n$, then least $q$ there. Matching and Kneser give $n>10$ and $q>1$. Pad to $qn-9$ and complete centered colors to stars, including any empty colors. If $a_i\ge q$ stars are centered at $i$, restricting off $i$ saves at smaller order. If every $a_i>0$, removing a complete layer saves at smaller $q$. Thus $w_i=q-1-a_i\ge0$, with maximum $q-1$. Removing stars leaves $n-9+W$ names for $1+w(S)$, where $W=\sum_i w_i$. Minimize $W$ with each $w_i\le q-1$. If its maximum is $h$, adding $h-w_i$ stars at each point gives a uniform saving at $5h+1$, so $h=q-1$. A centered color would permit consuming one positive unit or restricting off an ordinary point. Hence all remaining colors can be enlarged to maximal nonstars.

Conversely completion at the largest weight converts a marked saving at **any** residue to a uniform saving with $q$ increased by that largest weight. Once uniform savings are excluded, adding the indicated stars realizes the marked optimum. This also explains precisely when a smaller-order result is available during the proof. [Normalization](five.md#normalization-and-capacities) · [Minimality](heavy.md#theorem)

## Which size-four theorem enters

The [size-four independent audit](../../stahl-four-all-orders/independent-audit-2026-12-23/AUDIT.md#fresh-finite-replay) gives the distinction between formula reconstruction and proof replay. Its later [57-margin certificate](../../stahl-four-all-orders/independent-audit-2026-12-23/PriceKernelAudit.md#scope) supersedes the earlier eight-row status. The ingredient for the deficiency argument is the **three-saving loss of 126** from [Multiple-Loss](Multiple-Loss.md#theorem), with $k=4$ and $a=9$. It is stronger here than the ordinary price statement. It does not require the entire one-saving loss proof. In particular, [the correction for marked sites](Marked-Radius-Audit.md#original-and-retained-orders) matters when reviewing the pair counts. The independent sets of the whole graph are charged only once. A charge that also retains the marked demand uses the ordinary induced graph and the actual support size.

## Status of this reconstruction

The grouped arithmetic at `6eefe3779` reproduced all 236 lines of [five.txt](five.txt), including the 961 profiles and the last row with $Q=3$ at orders 16 through 25. The [ten-loss check](ten-losses.md#replay-totals) reached 1,273 orbits, 606,828,866 nodes, 195,879 sums and 126,042,743 allocations. Other runs are in progress. The next checks are to reconcile the exact terminal profiles, verify the alternative signed-face arguments and record the separate counts for each group. No full Lean formalization is being claimed.

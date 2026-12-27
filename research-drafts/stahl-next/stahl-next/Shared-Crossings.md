# What a collection of local edge counts can spend

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A single inequality on every layer

Work in a minimum-order, minimum-mass rank-five saving as in [the reduction](heavy.md). Let $B$ be the marked points and $V$ the ordinary points. Use maximal colors. Write $e_C$ for the number of ordinary transversal edges of color $C$ and $E=\sum e_C$. These edges are simple by deletion.

For $A\subset B$ take the colors with a transversal pair inside $A$ as fixed. For each remaining color let $G_C(A)$ be the union of its ordinary neighborhoods at marks in $A$, a single set however many marks contributed. Write $g_C(A)=|G_C(A)|$. Only nonempty groups count. Let $s_A$ count ordinary edges of colors supplying groups and $r_A=\sum_C g_C(A)$. No fixed color has an ordinary edge, by the star and triangle classification. Thus the remaining edge count is $E-s_A$.

For any family of layers $\mathcal A$, nonnegative weights $w_A$, and allowances $p_A(g)$, we have

$$
\sum_{A\in\mathcal A}w_A\left(s_A-\sum_{C:g_C(A)>0}p_A(g_C(A))\right)_+
\le \sum_C\sum_{A:g_C(A)>0}w_A(e_C-p_A(g_C(A)))_+.
$$

Here fixed colors have group size zero. Indeed choose the layers on which the left inner sum is positive, then interchange the sums and discard the negative terms. The same proof works for any real-valued load attached to a color and layer. This is the support function of independently choosing a subcollection of layers on the left, relaxed to choosing separately for each color on the right. The relaxation is exact if and only if at each positive-weight layer the nonzero deviations have a common sign. Its precise loss is the smaller of total positive and absolute negative deviations there.

For all $a$-subsets of the $z$ marks take $p(g)=jg$ with $j\ge1$. Only ordinary stars can pay. Indeed marked stars have zero ordinary edges and a triangle supplying ordinary edges and a group has just one ordinary edge and group size two. A star at an ordinary point with $t$ leaves, $k$ marked, contributes a singleton exactly when at least one marked leaf lies in $A$. Consequently

$$
\sum_{|A|=a}(s_A-jr_A)_+
\le \sum_{O_{tk}} \left[\binom za-\binom{z-k}a\right](t-k-j)_+.
$$

At $a=1$ the sharper allowance $j$ for singletons, one for pairs and zero otherwise works with the same right side. At $j=2$ this recovers the [order-28 inequality](ORDER28.md#a-local-inequality-with-a-global-cost). At $a=2$ one may use the positive part of $\ell-e-jr$ in the pair minimum, where $\ell\le E$, $e$ is the remaining edge count and $r$ the untruncated group total. Set this term to zero on the truncation bin. All inequalities can be priced simultaneously. For selected unit layers only, an ordinary star with $k$ marked leaves can charge at most $\min(k,|Y|)$ out of a selected set $Y$.

## A compatibility obstruction lost in every scalar test

There is a second constraint that remains even after taking **all** the positive-part inequalities. For a set $A$ of marks define $b(A)=|A|+e(A)-1-q(A)$, where $q(A)$ counts the fixed colors. For any ordinary set $D$ with $|A|+|D|\le n-10$,

$$
\#\{C:G_C(A)\cap D\ne\varnothing\}
+\#\{C:G_C(A)\cap D=\varnothing,\ C\text{ has an ordinary edge in }D\}
\le |D|+b(A).
$$

Use nonempty $A\cup D$. The two sets of colors and the fixed colors are disjoint. All disappear on deleting $A\cup D$. One more than the displayed bound would pay for the deleted points and their weights, giving a smaller saving. This proof counts a color once even if several edges witness its deletion. Extra colors having no transversal pair in the set but no surviving member can be added to the left.

Here are consequences that hold throughout orders 16–27.

* At one unit $y$, each ordinary point is in at most two groups. Draw a multigraph on the colors with one edge for each doubly hit point joining its two colors. **This multigraph has matching number at most one.** Two disjoint edges would erase four colors by deleting the unit and the two ordinary points. More generally a matching of $b(A)+1$ disjoint color pairs witnessed at distinct points is impossible if $|A|+b(A)+1\le n-10$.
* A pairwise intersecting set of two-element edges is a star or a triangle. In a star all double hits lie in one group, hence there are at most four. In a triangle with parallel edges the sum of its three group sizes bounds twice the number of hits. In fact if a size-four group occurs, it is an ordinary four-set $Q$ of leaves at $y$. At least two survivors remain by [one-trace repair](repair.md#exceptions-through-a-common-trace), since a single survivor can be repaired using an ordinary leaf. At most one other color can occur at $Q+y$ when a surviving extension is by a unit. With at most one double there must be such an extension. Every group meeting $Q$ occurs there. Hence a size-four group cannot be a triangle vertex. The triangle therefore has at most $\lfloor9/2\rfloor=4$ edges with multiplicity. This proves **at most four double hits in all**, including multiplicities, and $r_y\le m+4$.
* If two singleton groups coincide, their two colors cannot meet any other group at a different point. Every other group is therefore disjoint from all the others. This makes the aligned excess formula exact for that list. Two distinct nonsplit repeated pure exceptions cannot share a unit. Their two pairs of colors would give the forbidden matching, or violate the two-hit bound at the same point. Thus with six through nine unit marks at most one pure exception has a same-center second copy. The same conclusion holds with one double and support at most eight, since two five-sets then meet in at least two marks.
* With a coincident singleton pair at $v$, take any $D$ consisting of $v$ and one representative from each of some other groups. If $|D|\le n-11$, every ordinary edge inside $D$ must belong to a represented color. The first count already equals $|D|+1$. This restriction couples the ordinary graph to the individual lists.

The gap between the two principles is literal. Put four singleton groups at two ordinary points in two coincident pairs and give their colors no ordinary edges. All the scalar positive-part inequalities for nonnegative allowances hold with both sides zero, yet the three-point deletion is impossible. Such local stars can even be realized by four individually intersecting Hilton–Milner families with ordinary centers at the two points and a common five-mark exception. This is an obstruction to the scalar relaxation, not a saving.

## Computational target

At 27 the six-mark ground has 21 ordinary points. Both the ordinary four-leaf trace and the trace with three marked leaves must be allowed by the current erasure proofs. In particular a split excludes mixed traces at its own unit marks, while the all-ordinary trace remains possible. The three-exception case for a marked three-leaf class must also be restored where the proof used the order-28 erasure. The central question is whether one can enforce the deletion inequality on actual incidences and the ordinary degree and triangle prices in the same calculation.

# A cut metric test on the high sets

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Balanced measures](Balanced-Row-Graphs.md#the-price-test) · [Shadow test](Weighted-Cuts.md#a-shadow-test-on-two-extra-points) · [Signing costs](Signing-Costs.md#when-the-minimum-is-one)

Let $n=2k+h$, $k\ge2$, $h\ge2$, $m=k+1$. Choose any collection $\mathcal H$ of high $m$-sets in a complementary cut. All $k$-sets are low. Write $d(V,W)=m-|V\cap W|$ for the Johnson distance. Use two lists of unordered pairs on $\mathcal H$.

* Near pairs have $d=1$.
* Far pairs have $i=|V\cap W|\in\{0,1,2\}$.

One may omit pairs of either type. For $m=3$ there may be a pair on both lists, with the two occurrences treated separately. In the two-spare case omit $i=0$ since complementary high sets are forbidden.

## A sufficient metric obstruction

**Theorem.** If there is no $\ell_1$ distance $D$ on $\mathcal H$ satisfying
$$
       D(V,W)<1\quad\text{on near pairs},\qquad
       D(V,W)>d(V,W)\quad\text{on far pairs},                        \tag{1}
$$
then there is a balanced row certificate with load-to-defect ratio $k$ using only the $k$-sets and the complements of members of $\mathcal H$. Thus the cut rules out savings in every residue $r<k$ with arbitrary marks.

Here a finite $\ell_1$ distance can be a pseudometric, equivalently a nonnegative combination of binary cut distances. Finite-dimensional $\ell_1$ realizations suffice by separating each coordinate into threshold cuts. Any collisions can also be removed by a small perturbation in (1).

First, absence of (1) is equivalent to the existence of nonnegative near weights $u$ and far weights $w$ such that
$$
\begin{aligned}
 u(\delta A)&\ge w(\delta A)\quad(A\subseteq\mathcal H),\\
 \sum_e u_e&=\sum_e d(e)w_e>0.                                      \tag{2}
\end{aligned}
$$
Here $\delta A$ denotes the pairs across $A,\mathcal H\setminus A$ in the appropriate list. In fact minimize $\sum u_e$ under the cut inequalities and $\sum d(e)w_e=1$. The point cuts $\{V:x\in V\}$, summed over $x$, give $\sum u_e\ge1$. If all far pairs can be linked by near paths this program is feasible. Its dual maximizes $t$ over cut distances with $D\le1$ on near pairs and $D(e)\ge t d(e)$ on far pairs. The coordinate indicators divided by two give the Johnson distance, with $t=1$. If no near path links the endpoints of some far pairs, those pairs can be deleted from both programs since the near-component cuts force their weight to vanish and multiples of the same cuts can make their distances arbitrarily large. With no far pairs left, (1) holds directly. Otherwise finite linear programming duality and a small rescaling give the equivalence.

For (2) put $s=\sum w_e>0$. Construct nonnegative site weights $a_K$ and high weights $b_V$. At each high set $V$ use the following contributions.

* A near pair $VW$ adds $u_{VW}$ to the site $V\cap W$, once at each end.
* A far pair $VW$ with intersection $I$ adds $w_{VW}$ at $V$ to each of the sites $V-x$ for $x\in I$.

Define
$$
 b_V=\deg_u(V)+\sum_{W:\ VW\text{ far}}(|V\cap W|-1)w_{VW}.
$$
This is nonnegative by the singleton cut in (2). The total site contributions at $V$ are $b_V+\deg_w(V)$. Consequently
$$
 \sum b_V=2\sum u_e+2\sum (i_e-1)w_e=2ks,\qquad
 \sum a_K=2(k+1)s,
$$
where $i_e$ is the far pair intersection size.

For any intersecting family $\mathcal G$ of sites let $A$ be its shadow in $\mathcal H$, consisting of the high sets containing some member of $\mathcal G$. Among the site contributions at the active vertices $V\in A$, missing sites must cost at least
$$
                 u(\delta A)+2w(E[A])\ \ge\ \sum_{V\in A}\deg_w(V),       \tag{3}
$$
where $E[A]$ denotes the internal far pairs. Indeed the common site of a crossing near pair cannot be selected, so the active end loses its contribution. A far pair inside $A$ cannot have intersection zero. If it has unique common point $x$, the site at either end obtained by removing $x$ misses every site at the other end. Both such sites are therefore absent. If it has two common points $x,y$, then the sites obtained by deleting $x$ at one end and $y$ at the other are disjoint. Interchanging $x,y$ gives a second disjoint pair of sites, forcing at least two missed contributions. Charges from different pairs are added separately in the definition of $a_K$, so there is no conflict in counting them. The inequality in (3) is the cut condition.

It follows that $a(\mathcal G)\le b(A)$. This is the shadow inequality. For completeness, use the rows $K$ with weight $a_K$ and $N\setminus V$ with weight $b_V$. An intersecting selection can use only complements of high sets outside the shadow of its selected sites, so has weight at most $\sum b_V=2ks$. For the star at each point $x$, the site inequality gives
$$
              \sum_{K\ni x}a_K\le\sum_{V\ni x}b_V.
$$
Sum over the points. The sides equal $k\sum a_K$ and $(k+1)\sum b_V$, which agree. Hence all star bounds are tight, so the point loads are exactly $2ks$. The defect is $2s$, as asserted. All finite programs have rational data, so an integral repeated-row graph results by clearing denominators.

## The projective Johnson graph

For $h=2$ take all high sets. When the far list is restricted to $i=1$, the near and far pairs together are the edges of the Johnson graph modulo complementation. Each projective vertex is represented by its high orientation. An antipodal signing is determined by the subset $A$ of these representatives that it reverses from the given signing. Give the projective edges the nonnegative weights $u$ or $w$. The cost of a signing is the weight of the original Johnson edge orbits changing sign, counting each orbit once. The given signing has cost $\sum w$, and reversing $A$ changes its cost by $u(\delta A)-w(\delta A)$.

Thus (2) in this case is equivalent to a nonzero nonnegative edge weighting for which the given signing and all point-star signings are simultaneous minimum-cost antipodal signings. Indeed the cut inequalities say the given signing minimizes cost. Each point-star cost exceeds or equals this cost and their sum is $2(\sum u+\sum w)$, since every Johnson edge exchanges exactly two points. Equality for every point is precisely $\sum u=(m-1)\sum w$.

A path of $m-2$ high exchanges with endpoints meeting in two points is the simplest instance of the theorem. Take its near edges with weight one, and the far pair of endpoints with weight one. All cuts separating the endpoints cross the path.

## What failure of the shadow inequality supplies

The strict metric in (1) also has a direct construction from a fractional site coloring of uniform mass $k$ whose union on each high $V$ has mass strictly less than $k+1$. This is the separating assignment when the [shadow inequality](Weighted-Cuts.md#a-shadow-test-on-two-extra-points) fails. The same finite duality applies to any chosen list of high sets at any width. Enlarge each union, with private mass if needed, to one common mass $B$ with $k<B<k+1$. Write $P_V$ for the resulting sets of names and use
$$
                    D(V,W)=\frac{|P_V\mathbin\triangle P_W|}{2(B-k)} .
$$
For a near pair the shared site has at least $k$ names, giving $D\le1$. When $i=0$ the two palettes are disjoint and $D=B/(B-k)>m$. When $i=1$, each end has the $k$ names on the face deleting the unique common point, disjoint from the whole other palette. Thus $D\ge k/(B-k)>m-1$. When $i=2$ take disjoint faces at the two ends. Their two $k$-sets of names are disjoint. At most $2(B-k)$ names are in the intersection of the enlarged palettes, giving $D\ge(2k-B)/(B-k)>m-2$. Rescaling slightly makes all near inequalities strict too.

An arbitrary $\ell_1$ distance satisfying (1) need not arrive with those common site palettes. The theorem uses only absence of such a distance.

## Prices above the minimum still give balanced graphs

Keep any $h\ge2$ and any collection $\mathcal H$ of high $(k+1)$-sets. Use nonnegative weights $u,w$ on the same near and far lists. This time put
$$
   W=\sum w,\qquad
   R=\min_{A\subseteq\mathcal H}
       \big\{u(\delta A)+W-w(\delta A)\big\}>0 .
$$
Thus near edges ask for agreement and far edges for disagreement. **Require every point assignment $[x\in V]$ to attain the minimum.** The constant assignment may cost strictly more, so $W\ge R$. As above put
$$
        b_V=\deg_u(V)+\sum_{W':VW'\text{ far}}(i_{VW'}-1)w_{VW'} .
$$
Require $b_V\ge0$ everywhere, automatic if the far list omits disjoint pairs. Use these weights on $N\setminus V$ and exactly the site weights $a_K$ in the first construction.

**Quantitative theorem.** These weights are balanced. Their common point load $A_*$, defect $d_*$ and ratio are
$$
 \begin{aligned}
      A_*&=(n-1)R-(h-1)W,\qquad d_*=2R,\\
      A_*/d_*&=k-\frac{h-1}{2}\left(\frac WR-1\right).
 \end{aligned}                                                     \tag{4}
$$
In particular a sufficient condition for the full marked price on this cut is
$$
                          W/R<1+2/(h-1).                          \tag{5}
$$
At $h=2$ this recovers **every** strict signing certificate with price below three as a balanced graph.

To prove it, sum the point payments. Each near edge contributes twice its weight. On a far edge the point functions agree at $n-2(k+1)+2i=h-2+2i$ points. Hence
$$
   \sum_K a_K=2\sum u+2\sum i w=nR-(h-2)W,\qquad
   B:=\sum_V b_V=nR-hW .
$$
For any intersecting site selection with shadow $A$ the first inequality of (3) is unchanged. The resulting bound on the weight of the selected sites is
$$
     b(A)+w(\delta A)-u(\delta A)\ \le\ b(A)+W-R .
$$
The complementary rows in the selection have total weight at most $B-b(A)$. Thus the entire selection weighs at most $B+W-R=A_*$.

For a point $x$ put $A=\{V:x\in V\}$. Count the site weight through $x$ less $b(A)$ edge by edge. A near pair contributes minus its weight when exactly one end contains $x$ and zero otherwise. A far pair contributes its weight when exactly one end contains $x$ and zero otherwise, including for $i=0$. Thus the difference is exactly $w(\delta A)-u(\delta A)=W-R$. Adding the complementary rows through $x$ attains the preceding bound. Subtracting twice this bound from the total weight gives $2R$. Rational weights give an integer graph on clearing denominators. Real solutions of the strict criterion can also be taken rational by finite linear feasibility.

For $h=2$ orient each pair of complementary middle sets toward its high representative. Every edge of the [signing test](Signing-Costs.md#three-is-the-strict-threshold) becomes either a near pair or a far pair meeting in one point. Its cost for the given signing is zero or one respectively. Thus $R=1$ and $W=\tau$ for an optimum. In particular the optimum $\rho$ of the balanced graph test satisfies
$$
                             \rho\ge k-\frac{\tau-1}2.
$$
One may use only a [small subfamily of high sets](Five-High-Balls.md), in which case the ability to use $W>R$ can be essential.

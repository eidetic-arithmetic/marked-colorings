# A rank-independent finite problem for the leading coefficient

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Fix residue $r\ge1$, write $s=r+1$ and allow any rank $k\ge s$. Use the [distance convention](robustness.md) with $n-2r-1+\sum e_i$ names. The following optimization uses **only rank $s$**. The order of its search and its constraints are independent of $k$.

On $m\ge2s$ points take nonnegative integral marks $f$ fitting below the input marks under an injection. Put $W=\sum f_i$ and $b=m-2s+1+W$. Take $b$ intersecting families of $s$-sets. Say a family accepts $T$ of size at most $s$ if it contains every $s$-extension of $T$. Write $c(T)$ for the number accepting. Require
$$c(T)\ge |T|+f(T)-r\qquad(|T|<s).$$
Minimize
$$L=\sum_{|S|=s}(1+f(S)-c(S))_+.$$

**Theorem.** If $L_*$ is this minimum, then uniformly in the marks
$$R(n,e)=L_*\binom n{k-s}+O_k(n^{k-s-1}).$$
At $k=s$ integrality gives exact equality eventually. In the unmarked case there are no lower-level constraints to check and equality holds at every order. Thus the unmarked leading coefficient is exactly the least number of uncovered vertices in an ordinary one-name saving at rank $s$, over all orders. For arbitrary marks this gives the same constrained optimization at every ambient rank for the leading coefficient, with the input affecting only placement.

## Proof and finite bounds

Two disjoint accepted traces would extend to disjoint members since $m\ge2s$. Thus the accepted traces lift to all $k$-sets by testing their intersections with the $m$ points, rejecting larger traces. Reinstate stars to make up the differences of the marks and put $1+e_i$ stars at every outside point. The remaining demand is exactly $|T|+f(T)-r$, clipped at zero. Smaller traces cost zero, traces of size $s$ cost $L\binom{n-m}{k-s}$ and larger traces have lower degree. At $k=s$ using the original palette on all points for the reverse inequality requires the smaller-trace constraints. See [the finite-order formula](outside-points.md#finite-order-and-the-leading-coefficient) for a version which charges those losses explicitly.

For the reverse asymptotic inequality use an optimal entry of the [finite description](robustness.md#finite-description-and-converse). Eventually no trace of size below $s$ can be deficient. Keep just the points with positive signed weights, padding to $2s$ with zero weights if needed. We may add ordinary zero points to the special set first. Restrict the accepting traces to this ground and close upward to rank $s$. Their families remain intersecting. Removing negative weights increases the sum of retained weights by their absolute mass, so add that many empty classes to restore the sum identity. At each padding zero put one full star and change its weight to one. This adds exactly as much coverage as demand, including on smaller traces. The resulting marks are the positive parts of $w_i-1$. Every previously accepted trace of size at most $s$ is still accepted. Hence all smaller constraints hold, and the cost at level $s$ is at most the original leading coefficient. This proves the reverse bound.

For finiteness one can always achieve $B=\binom{2s}s/2$ by taking one side of every complementary pair on $2s$ unmarked points. At that order complementary pairs force at least $B$ losses even with marks. At larger orders remove a star-contained class after filling it to a star. Consume a mark at the center if present, otherwise delete the center. All smaller constraints persist since acceptance can only increase under restriction for retained traces, and the cost cannot increase. Thus one needs only the baseline and nonstars with
$$\binom ms-(m-2s+1)M+W(A-M)<B,\qquad
A=\binom{m-1}{s-1},\quad M=A-\binom{m-s-1}{s-1}+1.$$
This follows by Hilton–Milner. Here $A>M$ and $M$ has degree at most $s-2$, so both order and weight are effectively bounded. This also makes the error estimate uniform. In particular the coefficient vanishes precisely when some bounded palette satisfies every constraint through rank $s$.

## Residue three

The [exact rank-four theorem](distance.md#consequences-in-higher-ranks) gives $L_*=35,30,27$ at orders eight, nine and ten or more respectively, independently of the marks. At rank four this equals the true distance even at finite order. For $k\ge5$ the sharp leading term is $27\binom n{k-4}$. Here are the reductions used on the way to that theorem.

Here are the preliminary weight bounds for a strict improvement by order, from [radius_core.py](radius_core.py).

| Order | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Weight | 2 | 4 | 5 | 5 | 5 | 5 | 5 | 5 | 4 | 3 | 2 | 1 |

**Correction, December 26.** The earlier all-point test charged
extra demand at marked sites but gave no payment to the forced
memberships on them. Two forced colors can pay both incidences at
a site with one unit. Use [the ordinary-ground test](Multiple-Loss.md#two-safe-tests-on-the-pairs)
with the actual support. The replay now rejects a zero support
parameter for positive mass. It uses Hilton–Milner below 13 and
the [forward differences](triangle_radius.py) from 37. The larger
preliminary table is intentional.

For unmarked problems the [endpoint argument](endpoints.md) at
19 and [neighborhood price](neighborhood-price.md#no-marks) at
18 apply as before. For positive mass use the
[three-exception bound](center-loss.md#restricting-the-other-classes)
from [two savings](two-savings.md#theorem) before relying on
any of the former marked order cutoffs. This handles masses five
and four, and [the revised three-unit test](three-loss.md#theorem)
uses an allowance of 29 at orders thirteen and fourteen.

## Retaining an independent set in the price calculation

In the unmarked case at 19, a star-free strict improvement after maximal enlargement has twelve classes. They must have one of these nine profiles, where a digit counts transversal pairs in a star and 5 denotes a triangle.

```
000444444445
001144444444
001344444444
001444444444
001444444445
011144444444
011244444444
011444444444
111144444444
```

In particular at least eight classes are Hilton–Milner. Here is the strengthened graph bound used by [pinned.py](pinned.py).

For any graph with a prescribed independent set $F$ of size $f$, minimize $I_4+p|E|$ for fixed nonnegative $p$. Among minimizers maximize the sum of squared true-twin class sizes outside $F$. The induced graph outside $F$ is a union of cliques, each with identical links to $F$ within the clique. Indeed if adjacent outside vertices have different closed neighborhoods, replace the entire smaller twin class by copies of the other, or conversely. The objective is affine in the split of their combined size since an independent set uses at most one vertex of their union and the internal edge count is fixed. Both endpoints must minimize, and merging increases the tie breaker. No vertex of $F$ has been cloned.

For a partition of the outside vertices let $a_t$ count independent outside $t$-sets, given by the elementary symmetric polynomial of the part sizes. If there are $x$ edges between the two sides, the sum over vertices in $F$ of their outside nonneighbor counts is $z=f(n-f)-x$. Each such neighborhood of nonneighbors consists of whole parts. For each $t=1,2,3$ take the lower convex hull of the points
$$\left(\sum_{i\in J}p_i,\ e_t((p_i)_{i\in J})\right)$$
over subsets of the parts of sizes $p_i$. By convexity the hull evaluated at $z/f$, multiplied by $f$ and rounded down, bounds below the number $S$ of compatible pairs of one vertex in $F$ and one outside independent $t$-set.

Count these pairs in the other direction. For $a_t>0$ write the lower bound as $qa_t+r$ with $0\le r<a_t$. By discrete convexity there are at least
$$a_t\binom q{4-t}+r\binom q{3-t}$$
independent four-sets with exactly $t$ outside vertices. Add the two unmixed counts and the edge price, minimizing over partitions and $x$. Each price thus supplies a valid affine bound for arbitrary graphs with that independent set.

Apply this to the union of transversal pairs. Omitting each star center and two vertices per triangle leaves an independent set of at least the size used in the script. The total pair count with repetitions bounds the edge count above. Independent four-sets need exceptional incidences or losses, with zero exceptional allowance for triangles. The checker combines this with the [earlier elementary and price bounds](four.md) and tests all multisets of twelve class types. Surviving profiles need not be realizable.

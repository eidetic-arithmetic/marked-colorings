# Common labels and exchanges on the four-skeleton

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models. Astra developed the clique and cycle argument and the repair at sites having only low extensions. The order and incidence bound uses the same argument on selected faces.

This argument applies at every rank with two spare points. The last step uses the obstruction in [Two-Unit-Deficit.md, The four-dimensional obstruction](Two-Unit-Deficit.md#the-four-dimensional-obstruction). The calculation on ten vertices is replaced by a cycle argument.

## The alternative

Let $m=k+1\ge 3$, $|N|=2m$, $s\ge 0$ integral and $b=ks+1$. Use a palette of $2ms+3$ names. Write $P_K$ for lists of size $b$ on $k$-sets and $P_X$ for lists on $m$-sets, increasing under inclusion, with $P_{\bar X}=\overline{P_X}$. Complements on the two sides refer to their respective ground sets. Call $X$ high for $|P_X|\le ms+1$ and low otherwise. Complementation interchanges the types. For $i\in X$ and neighboring middle sets put
$$
 M_i(X)=P_X\setminus P_{X-i},\qquad
 C_X=\bigcap_{i\in X} P_{X-i},\qquad
 e(X,Y)=|P_X\cap P_Y|-b.
$$

**Theorem.** Either some high has at least two common names, or some neighboring highs have $e(X,Y)>0$. Both tests concern the given exact site lists. They also hold with arbitrary marks $e_i$ in place of $s$, using high cap $e(X)+1$ and subtracting $e(X\cap Y)+1$ on each edge. Indeed add stars to equalize all marks. A star changes neither the common lists nor the edge excesses.

In fact [a definite number of sites must exhibit one of the alternatives](#the-test-in-every-order). For positive marks, after [a change of site lists and extension](#replacing-one-name-at-many-sites), some high has at least two common names.

Indeed any high with $\tau_X=ms+1-|P_X|$ has
$$
 |C_X|\ \ge\ |P_X|-m(s-\tau_X)=1+(m-1)\tau_X.
$$
Argue under the contrary hypotheses

1. $|C_X|=1$ for each high $X$.
2. $P_X\cap P_Y=P_{X\cap Y}$ for every pair of adjacent highs.

The first gives $\tau_X=0$, pairwise disjoint $M_i(X)$ of size $s$ and a partition
$$
                         P_X=\{c_X\}\sqcup\bigsqcup_{i\in X}M_i(X).
$$
Also $|P_Y|=ms+2$ on the lows. All larger original site lists can be trimmed to $b$ before making this test. There is no distance-two hypothesis and no restriction on the number of defective exchanges at a vertex.

## Defects in two cliques

Call a mixed edge defective if $e(X,Y)>0$. An upper clique comprises the entries $H_a=U-a$ for $a\in U$, $|U|=m+1$. A lower clique comprises the entries $K+a$ for $a\notin K$, $|K|=m-1$. In the upper clique put
$$
                  Z=\bar U,\qquad R=\overline{P_Z},\qquad
                  D_a=R\setminus P_{H_a}=P_{Z+a}\setminus P_Z.
$$
The palette $R$ has $(m+1)s+2$ names. Each $D_a$ has size $s+1$ for a high entry and $s$ for a low entry.

Suppose the upper clique has at least two highs. Any name active at a high entry is active at all but at most one of the entries, by the disjointness of its missing sets. Thus a name in two $D$'s is absent at every high. For distinct high indices $a,a'$ we obtain
$$
 D_a\cap D_{a'}=\bigcap_{H_t\ {\rm high}} D_t=:D_0,\qquad |D_0|=1,
$$
the size following from $|P_{H_a}\cap P_{H_{a'}}|=b$. If $H_j$ is low then $D_a\cap D_j=D_0\cap D_j$, and counting gives
$$
                      e(H_a,H_j)=|D_0\cap D_j|.
$$
At most one low $H_j$ can have $D_0\subseteq D_j$. The $D_j$ for the low indices are pairwise disjoint since the corresponding $Z+j$ are neighboring highs.

Consequently, if an upper clique has at least two highs, its defective edges, if any, go from all the highs to a single low, with excess one. Dually, in a lower clique with at least two lows, any defects run from a single high to all lows. Moreover in that lower clique, if $X$ is the high incident to defects, the single extra name
$$
                    (P_X\cap P_Y)\setminus P_K
$$
is the same for every low $Y$ in the clique on $K$. This is exactly the singleton $D_0$ in the complementary upper clique. Defect status is unchanged on complementing a mixed edge since the two palette sizes sum to the whole palette size.

## One transposition for a split

Call an edge $X,Y$ of highs split when $c_X\ne c_Y$. Use its upper clique, with $X=H_a$, $Y=H_{a'}$. For each retained $i\in X\cap Y$, both $M_i(X)$ and $M_i(Y)$ contain $D_i\setminus D_0$. Indeed those names are active at both highs and inactive at $H_i$, which contains both $X-i$ and $Y-i$. This accounts for all $s$ names except possibly at the single low index $i$ incident to the defects. There it accounts for $s-1$.

Compare the two partitions of the common site palette $P_{X\cap Y}$ into a common name and the retained missing sets. If the common names agree, all retained sets agree. Otherwise a single retained index $i$, called the pivot, satisfies
$$
              M_i(Y)=(M_i(X)\setminus\{c_Y\})\cup\{c_X\},
              \qquad M_j(Y)=M_j(X)\quad(j\in X\cap Y,\ j\ne i).
$$
The entry $H_i$ is low and defective to both highs. In particular $c_Y$ is the one extra name at $X,H_i$, since it lies in $P_{Y-i}$ and not in $P_{X-i}$.

**Fixed pivot rule.** At a given high $X$ all split neighbors using the same pivot $i$ have the same common name. Their low entries $H_i$ in the preceding paragraph lie in the lower clique on $X-i$. If there are at least two such lows, use the identical extra name there. If there is only one, use the single extra name on its edge to $X$.

In each upper clique the highs now have at most two labels, since all splits use one pivot. In each lower clique the same bound holds. Three different labels would give two distinct pivots from the first of the three highs, by the fixed pivot rule. On the shared site the other two partitions would then differ at two retained indices, contradicting the transposition rule. This proves the bound on every clique since every Johnson clique lies in one of the two types, as is seen by fixing one edge. Any other vertex of the clique either contains its intersection or lies in its union, and vertices strictly of opposite kinds are nonadjacent.

## No visible pivot on an all-high square

Take $|B|=m-2$, four distinct points $x,y,p,q$ outside $B$ and four highs
$$
                    T_{ia}=B+i+a,\qquad i\in\{x,y\},\ a\in\{p,q\}.
$$
Call a pivot visible when it is one of these four points. Set $A_j=P_{B+j}$ for each of them. The disjoint missing sets at each high give
$$
               P_{T_{ia}}=A_i\cup A_a,\qquad |A_i\cap A_a|=b-s.
$$
Since $P_{T_{xa}}\cap P_{T_{ya}}=A_a$, we have $A_x\cap A_y\subseteq A_a$ for both $a$. Interchanging the two pairs yields
$$
                    A_x\cap A_y=A_p\cap A_q=:D.
$$
In particular all four $(A_i\cap A_a)\setminus D$ have the same size.

A split from $T_{ia}$ to $T_{ia'}$ with pivot $i$ puts $c_{T_{ia}}$ in $(A_i\cap A_a)\setminus D$, since it is absent at $B+a'$. Conversely a name in this difference belongs to $M_i(T_{ia'})$ but not to $M_i(T_{ia})$, forcing a split with pivot $i$. The analogous statement holds in the other direction. Hence one visible pivot would force visible splits on all four edges.

In that case $B+x+y$ is low and defective to $B+x+p$ and $B+x+q$. It is the only low in the lower clique on $B+x$, by the lower clique rule. Likewise for $B+y$. Choose $u$ outside $B+x+y+p+q$, possible since $m\ge3$. Both $B+x+u$ and $B+y+u$ are high. Each square obtained by replacing $p$ or $q$ by $u$ retains a visible split and hence has all four. Now $B+x+p,B+x+q,B+x+u$ have three different labels in their lower clique, impossible.

## Images of small cycles

Use chains over $\mathbb F_2$ throughout. The label image of a high edge is the edge between its two common names, or zero for equal names.

On a high cycle of length four or five, the contributions of the splits using a fixed pivot $i$ present throughout the cycle sum to zero. To see this, telescope the indicators of $M_i$ using the transposition rule. The resulting label edge sum from that pivot has zero boundary. Each consecutive run of such splits alternates between two labels by the fixed pivot rule, hence contributes at most one edge after cancellation. A cyclic list of length at most five has at most two runs of a specified kind, with a full list counted as a single run. A sum of at most two edges with zero boundary is zero. In particular every all-high square above has zero label image.

Now take a four-face with vertices $B+i+j$ for $i,j$ among five varying points. The graph of its highs is the line graph of the graph $G$ on the five points with the high pairs as edges.

**Every cycle of this high graph has zero label image.** Star triangles already have zero image by the two-label bound. Modulo star triangles, cycles of a line graph are generated by the simple cycles of the original graph. Indeed replace each turn between two edges at a point by a passage through that point in the subdivision of $G$. This sends cycles to cycles. Conversely replace each point in a closed walk of the subdivision by a turn. The ambiguity at a point is a cycle among its incident edges, generated by triangles of their clique. This proves the assertion about generators. Triangles and four-cycles from $G$ have zero label image by the clique and square results. A five-cycle with a chord reduces to shorter cycles.

If a chordless five-cycle occurs then $G$ is exactly the pentagon. Write its edges as $i,i+1$ modulo five. The invisible pivots, those in $B$, contribute zero as above. A visible split between $i,i+1$ and $i+1,i+2$ has pivot $i+1$ and makes the diagonal $i,i+2$ defective to both highs. Split indices $i$ and $i-2$ cannot both be visible. In the lower clique on $B+i$ the two visible diagonals are low, and two different highs would be incident to defects. Thus at most two splits are visible, since distance two also gives a five-cycle on the indices. The remaining label edge sum again has at most two edges and zero boundary. This proves the cycle assertion.

## The four-dimensional obstruction

The four-skeleton of the hypersimplex of $m$-subsets of $2m$ points has a free complement action on its cells. Indeed each proper face fixes some coordinates at zero or one. A positive-dimensional face of dimension $j$ varies on $j+1$ coordinates, with a fixed number of them selected. In particular all faces through dimension four have diameter at most two in the Johnson graph. There is an equivariant map to this skeleton from $S^4$ with its antipodal action. Radially project a centered four-sphere in a five-dimensional subspace of the affine span onto the boundary, then apply cellular approximation equivariantly. One can do this on each pair of hemispherical cells by ordinary relative cellular approximation on one cell and reflection on the other.

Label a high $X$ by $+c_X$ and a low $L$ by $-c_{\bar L}$. No opposite pair occurs at distance at most two. Indeed $X$ and $\bar L$ then meet in at most two points, so choose disjoint facets, and disjoint sites have disjoint palettes by extending to complementary middle sets.

Map cellular chains equivariantly to the complex of signed names allowing at most two of each sign and no opposite pair in a simplex. Use simplicial images on vertices, edges, triangles and tetrahedral faces, with repetitions giving zero. For a monochromatic octahedral face use zero, as all its boundary triangles map to zero. For any other octahedron subdivide along a mixed diagonal if one exists, otherwise the diagonal of the minority sign. Take the sum of the simplicial images of the four tetrahedra. With a mixed diagonal same-sign vertices in any tetrahedron form a clique. In the other case each tetrahedron has two of each sign. Make the choices in complementary pairs of faces. The boundary of the assigned chain is the prescribed triangle sum.

Use zero on four-faces. To check the boundary it suffices to consider the type selecting two out of five variable points, by complementation and the immediate simplex case. Fix two distinct negative labels $u,v$. For every tetrahedron on the subdivided boundary having two highs and two lows with those labels, record the **actual edge of high vertices**, for now allowing an added diagonal. These edges form a cycle modulo two. Indeed each triangle with a high vertex and the two indicated negative labels occurs twice. A tetrahedron with just one high has its three lows in a clique, hence at most two negative labels, and contributes an even number of these triangles at the high. Monochromatic octahedra can be ignored in this count.

The only possible added high edge is a minority diagonal. For each such diagonal its multiplicity is even, since the four equatorial lows form a square whose negative label edge sum vanishes by complementation and the square result. Thus the recorded cycle uses actual high edges. By the preceding section its label image is zero, precisely the required vanishing for all tetrahedron images using $u,v$. This holds for every pair $u,v$, so the whole boundary maps to zero.

The resulting augmentation-preserving equivariant chain map to a complex of dimension three is impossible. Composing with the sphere map gives chains $c_j$ from one hemisphere in each dimension through four, satisfying $\epsilon c_0=1$, $\partial c_j=(1+\iota)c_{j-1}$ and $c_4=0$, with $\iota$ sign reversal. Since the simplex basis is free in pairs, $\ker(1+\iota)=\operatorname{im}(1+\iota)$. Descending from $c_4=0$ gives $c_j=\partial b_{j+1}+(1+\iota)b_j$ for each $j$, contradicting augmentation at $j=0$.

## What can be weakened

The topological step needs only the following conditions on the signed labels.

* Opposite labels are excluded through distance two and each clique has at most two labels of each sign.
* High squares have zero mod-two label image. In each two-of-five face a pentagon of high pairs without a high chord has zero label image.

There is no requirement that a clique have at most three signed labels in total. Nor is it necessary to forbid two defective exchanges with disjoint point pairs.

The hypotheses on palettes are used to obtain a single transposition on a split and to force any visible split on a square to propagate to incompatible lower cliques. To extend the proof one needs control when a high has several common names, or when two adjacent highs have extra intersection off their shared site. In the second situation the one-transposition calculation can fail because $D_0$ can have more than one name. The present proof gives the stated alternative and does not exclude either of its outcomes.

## The test in every order

Call a site $K$ bad if it is a facet of a high with at least two common names, or if two high extensions of $K$ have an extra shared name outside $P_K$.

**Theorem.** In every linear order of the ground the explicit collection below, of size at most $5280m^4$, contains a bad site. Consequently there are at least
$$
                         \binom{2m}{m-1}/(5280m^4)               \tag{1}
$$
bad sites. The collection depends only on the order. It does not depend on the marking or the coloring.

### Which sites suffice on one face

For each edge $X,Y$ to be tested include the two sites
$$
                   K=X\cap Y,\qquad Z=\overline{X\cup Y}.
$$
Thus testing the complementary edge requires no more sites. Test all edges of a chosen four-face and of its opposite. For each octahedral facet, in **each orientation**, write its six vertices as $B+i+j$ on four varying points. Choose one more point $u$ outside $B$ and those four, for example the first available. Test all edges of the two-out-of-five face with this added point and its opposite. This uses at most $2\cdot30(1+2\cdot5)=660$ sites per four-face, as a two-out-of-five face has thirty edges and a four-face has at most five octahedral facets. The extra point is available for $m\ge3$.

Suppose none of the tested sites is bad. We verify that the entire chain construction on the chosen four-face works. The issue is that a pivot may lie outside the varying coordinates.

1. All high ends of tested edges have singleton common lists. Every tested pair of highs shares just its site list. The dual statements hold for low ends by complementation.
2. For a tested edge of highs $X=H_a,Y=H_{a'}$ in their upper clique, define $D_0=D_a\cap D_{a'}$, a singleton. For any third index $i$, both $D_i\cap D_a$ and $D_i\cap D_{a'}$ are contained in $D_0$, by the disjoint missing sets at $Y$ and $X$, respectively. Thus $D_i\setminus D_0$ lies in both $M_i(X)$ and $M_i(Y)$. If $H_i$ is high, $|D_i|\ge s+1$, so this accounts for all $s$ slots. If low, its complementary high $Z+i$ has singleton common list since $Z$ is tested. Thus $|D_i|=s$ and at most one such low can contain $D_0$ in $D_i$, since these complementary highs over $Z$ share just $P_Z$. This proves the transposition rule, including the single extra name on each pivot edge. On an upper triangle of highs the same $D_0$ serves all three pairs, by the disjoint missing sets at the three highs.
3. In the fixed pivot rule, two different low partners $L,L'$ of the same high $X$ have complementary highs with singleton common lists by step 2. The extra name on $X,L$ must also occur at $L'$. Otherwise it would be active at the high $\bar L'$ but absent at both $\bar X,\bar L$ in its upper clique. This proves the rule even if the edge $L,L'$ was not tested. The clique label bounds follow as before.
4. In a lower clique of tested entries, two lows have complementary highs with singleton lists and a tested edge. Their two gain lists off the common site intersect in one name. Every defect to one low is a defect to both with this name, by the argument of step 3. Two tested highs sharing just the site list cannot both have such a defect. This is all that is needed about lower cliques on the visible points, including those with the added $u$.

Hence all the triangle, square and pentagon checks go through on the chosen four-face and its boundary. In particular when a square of lows is the equator of an octahedron we have included the extra point needed for its complementary square. The added faces supply only local tests, so no further enlargement is required.

### Exposed faces of an ordered ground

Use the given positions $1,\ldots,2m$ and project the hypersimplex to $\mathbb R^5$ by sending the $j$th coordinate vector to $(j,j^2,j^3,j^4,j^5)$. The image is a five-dimensional centrally symmetric polytope. Indeed six distinct moment points are affinely independent, and the hypersimplex spans its sum hyperplane. Complementation gives central symmetry.

For a nonzero linear objective the scores at the positions are the values of a nonconstant polynomial of degree at most five. A maximizing middle set takes the $m$ largest scores, with freedom only among positions tied at the threshold. Such a tie has at most five positions, so the exposed face upstairs projects affinely isomorphically to the exposed face downstairs. In particular each fiber over a boundary point is a singleton. The inverse boundary map is continuous by compactness and equivariant, giving a cellular four-sphere in the four-skeleton.

A facet downstairs must have five ties, with $r\in\{1,2,3,4\}$ of them to take. Relative to the threshold polynomial the six gaps around these positions alternate in sign. Thus we can list facets by taking five positions and either sign orientation for which the positive gaps have total $m-r$ points. The negative ones have total $m-5+r$. The number of facets is at most
$$
             2\sum_{r=1}^4\binom{m-r+2}2\binom{m-3+r}2
                        \ \le\ 8m^4,
$$
interpreting infeasible counts as zero and bounding each binomial by $\binom{m+1}{2}$. Here the two sides count weak compositions into three gaps. At $m=3$ some choices are indeed infeasible.

For each of these facets use the preceding site tests. This is at most $5280m^4$ tests even with repetitions. If they all passed, choose the octahedral diagonals in antipodal pairs on this four-sphere. The very same chain proof would contradict the hemisphere relations, using the cellular sphere in place of the map to the entire four-skeleton. Thus some site is bad. Uniformly relabeling the positions proves (1).

## Replacing one name at many sites

There is an exact exchange for the second alternative when all high common lists are singletons. It works also for arbitrary marks. We give it directly with sizes $|P_K|=e(K)+1$.

Suppose $X=K+x$ and $Y=K+y$ are high and share $c\notin P_K$. Then
$$
               c\in P_{K-t+x}\cap P_{K-t+y}\qquad(t\in K)         \tag{2}
$$
by disjointness of the missing sets at $X,Y$. Every site $V$ disjoint from $K$ with $c\in P_V$ must contain $x,y$. Every middle extension $T$ of $V$ has at most one point of $K$. Choose $t\in K$ so $T$ misses $K-t$. Then $T-x,T-y$ miss the corresponding two sites in (2), so both omit $c$. Hence $T$ is low.

Every site $V$ with **only low extensions** has at least one spare name in the intersection of all its middle supersets. Indeed the opposite upper clique consists entirely of highs $H_a=\bar V-a$. As in the clique calculation, for $D_a=P_{V+a}\setminus P_V$ any name in two $D$'s belongs to all of them. For $a\ne a'$,
$$
            |D_a\cap D_{a'}|=1+
                     |P_{H_a}\cap P_{H_{a'}}|-|P_{H_a\cap H_{a'}}|
                              \ \ge\ 1 .
$$
This uses only singleton common lists at the highs, without a tight edge assumption. The identity follows by complementing the two middle sets and using $|P_{H_a}|=e(H_a)+1$.

Erase $c$ on all sites with only low extensions that carry it, replacing it on each by a spare name as above. The new lists are still contained in all their old middle supersets, hence satisfy disjointness. No facet of any high has changed. Now add $c$ at $K$. No site disjoint from $K$ carries it, by the first paragraph. This gives one surplus membership there.

Keep $P_X,P_Y$ fixed. One can reextend all lists to complementary middle palettes respecting these prescriptions. For any middle set $T$, the two unions of the new lists on its facets and on the facets of $\bar T$ are disjoint. Assign any remaining names arbitrarily to one side or the other, respecting the two fixed complementary pairs. Their required containments hold since $c$ was already present at $X,Y$.

In particular if $e(K)>0$ one can restore exact sizes with at least two names common at $X$. The old common name and $c$ now both occur at every facet. Drop any old name at $K$ other than the old common name.

**Scope.** If $e(K)=0$, the exchange still gives a surplus with both names common at $X$. Restoring the exact size one there cannot keep both. The exact-size conclusion always applies after equalizing the marking to a positive $s$ first. In either case the exchange keeps the names themselves. It can change the high cut, since a middle superset of $K$ previously lacking $c$ must now gain it.

## Face replay

[The enumerator](common_labels.py) reads the sign gaps by evaluating the product with the five specified roots. It checks facet counts, complementary pairing, two facets per ridge and the site collection through $m=10$. At $m=10$ there are $12640$ facets, $47800$ ridges and $7964$ distinct tested sites among $167960$ sites. The estimates above deliberately count with repetitions. The computation checks the geometry only.

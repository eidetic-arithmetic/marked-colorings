# Projecting the matching cube onto two slabs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[The matching projection](Matching-Squares.md#an-exact-projection) · [The cube conditions](Axis-Star.md#the-cube-theorem)

## Removing one axis

Use the marked-edge conditions of [Axis-Star](Axis-Star.md#the-cube-theorem), with all bits and differences over $\mathbb F_2$. Remove an axis $c$. Write $B$ for the reversal on the original cube and $\bar h(y)=h(\bar y)$ for reversal on the reduced cube. Let $S$ be the set of reduced vertices representing marked $c$-edges and let $E_0,E_1$ be the two sets of marked horizontal edges. For $i\ne c$, write
$$
 h_i=f_i|_{c=0},\qquad k_i=f_i|_{c=1},\qquad
 \alpha_i=h_i+k_i,\qquad b=f_c.
$$

We may assume $\delta_c=0$. In fact replacing $f_i$ by $f_i+D_i p$ and $\delta_i$ by $\delta_i+D_i(p+Bp)$ preserves all $r_i,a_{ij}$ whenever $p+Bp$ is affine. Any invariant affine function occurs as $p+Bp$, by assigning $p$ on each antipodal pair. This lets us move the nonzero coefficient away from $c$ if necessary, and more generally change $\delta$ to any vector of odd parity.

Now $b+\bar b=r_c$. Using a further gauge with $p=Bp$, arrange that $b$ is supported on one vertex from each antipodal pair where $r_c=1$. To see this, let $b_*$ be the desired function. Solve $p_0+\bar p_0=b+b_*$ on the reduced cube and put $p_1=\bar p_0$. This makes $D_c p=b+b_*$. In particular
$$
             \operatorname{supp}b\subseteq S\cap\bar S.
$$
For $i\ne c$ we have
$$
                a_{ic}|_{c=0}=\alpha_i+D_i\bar b.
$$
If the left side is one, the opposite square contains a marked $c$-edge and the original square contains a marked $i$-edge. Thus $\alpha$ is supported on edges meeting $\bar S$. Moreover an edge of $\operatorname{supp}\alpha$ away from the support of $D\bar b$ is marked in at least one of the two original slabs.

Write $r_i^0,r_i^1,a_{ij}^0,a_{ij}^1$ for the original bits on the respective layers. For a reduced list $v$ denote its reduced tests by $r_i(v),a_{ij}(v)$. The remaining constants $\delta_i$ still sum to one. Direct substitution gives
$$
\begin{aligned}
 r_i(h)&=r_i^0+\bar\alpha_i=r_i^1+\alpha_i,\\
 a_{ij}(h)&=a_{ij}^0+D_i\bar\alpha_j
             =a_{ij}^1+D_j\alpha_i .
\end{aligned}                                                   \tag{1}
$$
The analogous formulas for $k$ exchange the roles of the layers.

For a vertex set $S$ write $\operatorname{st}(S)$ for the edges meeting it. The list $h$ satisfies the two support conditions with
$$
             E'_0=E_0\cup\operatorname{st}(S),
$$
and $k$ satisfies them with $E'_1=E_1\cup\operatorname{st}(\bar S)$. For $r_i(h)$ apply the first expression in (1) to each of the two opposite edges: a nonzero $r_i^0$ gives an edge in $E_0$, and a nonzero $\bar\alpha_i$ gives one meeting $S$. For the $i$-edge needed on a square with $a_{ij}(h)=1$, use the expression with $a_{ij}^0$. If its difference term is nonzero the square meets $S$. For the $j$-edge on the opposite square use the expression with $a_{ij}^1$: its difference term means the first square meets $\bar S$. The proof for $k$ is the reflected version.

Consequently if the minimum in dimension $n-1$ is $l$, then
$$
                    |E_0|+|E_1|+2|\operatorname{st}(S)|\ge2l.
                                                               \tag{2}
$$
With the [dimension-five bound](Matching-Squares.md#sharp-through-dimension-five) $l=16$, a six-dimensional example with at most 21 marked edges must have at least two marked edges in every direction. Indeed for $|S|\le1$, (2) requires at least $32-10|S|$ horizontal marks, and hence at least 23 marks in total.

## Assigning centers to opposite slabs

Here is a second allocation rule that does not require two radius-two balls. Call the vertices of $S\cup\bar S$ centers. Assign each center a bit $z$, opposite at antipodal centers. Require that centers of different bits have distance at least three. Define $A$ on an edge incident to a center of bit zero by $h$, and at a center of bit one by $k$. Define $B'$ using the opposite rule. This is consistent on edges through two centers. All other edges have $h=k$ and keep their common bit.

On a square containing a center the two projected tests are the original tests $a^0,a^1$ in the order given by its center bit. Indeed all centers on the square have the same bit, the opposite square uses the other bit, and $h=k$ on edges not incident to a center. The same holds for the $r$-test on an edge containing a center. On squares containing no center the four tests coincide, and on an edge containing no center the projected and both original $r$-tests coincide.

For each singly marked horizontal edge, choose whether to keep or exchange its original slab when allocating it to the projections. Edges marked in both original slabs go to both projected lists. To cover tests at a center square we may pin the choice on every singly marked edge in that square to the center bit. This stronger prescription also covers the $r$-tests through a center. On a square without a center a required pair of parallel edges is covered in each original slab. If it has no doubly marked edge, both edges are singly marked in different slabs; their allocation choices must agree. These equality constraints connect only edges of opposite physical slabs.

Call an edge doubly prescribed if it lies on squares with centers of both bits. First duplicate the singly marked doubly prescribed edges, so neither prescription on them matters. Then duplicate the smaller physical-slab class of all remaining singly marked edges. No equality constraint remains between unduplicated edges, and each of those obeys its sole prescription, if any. With $m_H=|E_0|+|E_1|$ and $q_*$ singly marked doubly prescribed edges this constructs two valid projections with total at most
$$
                   m_H+q_*+\left\lfloor\frac{m_H-q_*}{2}\right\rfloor .
                                                               \tag{3}
$$

An edge in direction $i$ is in a square with center $y$ exactly when its image after forgetting coordinate $i$ is within distance one of the image of $y$. In particular a doubly prescribed edge needs two oppositely assigned centers at distance at most three. Thus there are no doubly prescribed edges if centers of opposite bits have distance at least four.

This excludes two distinct aligned marks in the case where $S=\{s,u\}$ and $d(s,u)$ is one or four. After replacing the second center by its opposite if needed, assign $s$ and the adjacent center the same bit. Their antipodes receive the other bit, and the distance between opposite bits is at least four. With $m_H\le19$, (3) uses at most 28 marks, below the two projected lower bounds of 16 each. The same method covers two antipodally paired marks, and an antipodal pair together with a mark at distance one from one end. In the latter case $m_H\le18$ and (3) uses at most 27 marks.

There is a useful small test when the opposite centers have distance three. In each direction $i$ the edges carrying an equality constraint form a subgraph of the cube obtained by forgetting $i$. Its vertices are singly marked edges and its adjacency connects opposite physical slabs. A prescribed bit attaches a vertex to a source or a sink. The least number of duplications for these constraints is a vertex separator after removing doubly prescribed edges. The stronger prescriptions above may be weakened to just the parallel pairs that are actually required.

## Two opposite centers

Now work on the six-cube, so the reduced cube has dimension five. Suppose $S=\{s,t\}$ with $t=\bar s$. The argument also applies to $S=\{s,t,u\}$ when $u$ has distance one from $s$, after interchanging the two centers if necessary. We keep the dimension-five bound $l=16$.

The reduced cube consists of the two radius-two balls at $s,t$. Call them the low and high balls, respectively. A bridge joins the balls and has levels 2 and 3 as measured from $s$. By the support statement above, $h=k$ on bridges: the possible centers of $\alpha$ are $s,t$ and, when present, $\bar u$, all at distance at most one from their respective ball centers.

Take two new reduced lists $A,B'$ as follows. Use $h$ on low internal edges and $k$ on high internal edges for $A$, and use the reverse rule for $B'$. On a bridge both lists use the common bit. Allocate original marked internal edges by the same rule: low-layer marks in the low ball go to $A$, and low-layer marks in the high ball go to $B'$. For a bridge marked in both original layers, mark it for both projected lists. A bridge marked in just one original layer can be assigned to one or both projected lists.

For an edge and its opposite, the projected $r$-test is the original test of the chosen slab: at a low internal edge $r(A)=r^0$ and $r(B')=r^1$, with reversed roles at a high edge. On bridges $h=k$ both at the bridge and its opposite, so a nonzero $r$ forces both physical copies of each bridge to be marked. Thus the above allocation already satisfies all $r$-tests.

Let $Q$ be a reduced square. If it meets $S\cup\bar S$ on the low side, it has no high internal edge: all its vertices are within distance three of $s$ and at most one has distance three. Its opposite has no low internal edge. Thus on $Q$ the respective $a$-tests for $A,B'$ equal $a^0,a^1$. If it meets $S\cup\bar S$ on the high side, these roles reverse. It cannot meet these centers on both sides, since their mutual distances are at least three. If it meets none of the centers, both lists and both original layers agree on its edges and on those of its opposite, and all four tests are equal. To satisfy an $a$-test it suffices to treat each required parallel pair on its own square: $a_{ij}(Q)=a_{ji}(\bar Q)$ for each list, so the requirement on the opposite pair is accounted for in this way.

The parallel edges of a square have lower endpoint levels (measured from $s$) differing by one. A parallel pair therefore consists of internal edges on one side, or one bridge and one internal edge. An internal pair is already covered whenever required. If a parallel pair contains a bridge marked in just one slab, its internal edge can demand the bridge for at most one projected list. The demanded assignment is the one corresponding to that physical slab on the side of the internal edge. Indeed the projected test is the original test for that side and slab, or is equal to both original tests, and the original test must have a mark on at least one of the parallel edges. The assignment can be inconsistent only when there is a demand from each side. Duplicate just those bridges with inconsistent demands.

## Counting the duplications

Write $m_H=|E_0|+|E_1|$ and let $q$ be the number of duplicated, singly marked bridges. Each requires one demand from each side. If both projected $a$-tests are one on a square giving a demand, the other slab cannot use the bridge and hence has a mark on the internal parallel edge. Charge the demand to that horizontal mark. A fixed internal edge supplies at most three such charges: it runs from level one to level two relative to its nearer center, and at most three perpendicular directions turn it into a parallel bridge.

For $S=\{s,t\}$ every square giving a bridge demand has both projected tests equal, since it cannot contain either center. Consequently the $2q$ charges fall on internal marks, with multiplicity at most three. In particular $2q\le3(m_H-q)$. If $m_H\le19$, then $q\le11$ and the two projected palettes together use at most $m_H+q\le30$ marked edges, contrary to $2l=32$.

For $S=\{s,t,u\}$ with $u$ adjacent to $s$, write $d$ for the direction $su$, and put $v=\bar u$. A square giving a bridge demand from the low side has levels $1,2,2,3$ relative to $s$. If it contains an additional center this is $u$ at level one, and both varying axes avoid $d$. Its opposite contains $v$. Suppose only one projected test is one and the demand concerns its $i$-edges, with $j$ the perpendicular direction. Since
$$
           a_{ij}(A)+a_{ij}(B')=D_j\alpha_i+D_i\bar\alpha_j ,
$$
and $\alpha$ vanishes on the low square, $\alpha_j$ is nonzero on the $j$-edge at $v$ in the opposite square. Charge to a horizontal mark on that edge. This exists because the edge is not incident to $s,t$, the only possible support vertices of $D\bar b$. For a fixed such edge, at most three choices of $i$ can give this additional charge, since $i$ differs from $j,d$.

On a square giving a demand from the high side with only one projected test nonzero, the new center is $v$. Now the nonzero difference is $D_j\alpha_i$, so $\alpha_i$ changes on the internal edge parallel to the bridge. Its horizontal mark exists for the same reason and can be counted among the at most three ordinary charges on that parallel edge. Together, a horizontal internal mark has at most six charges, three from its own side and three from the possible low-side exception. Hence $2q\le6(m_H-q)$. Since $m_H\le18$, this gives $q\le13$ and total projected size at most 31, again a contradiction.

The bridge calculation gives the counts separately at the two sides. The assignment argument above gives the smaller totals in these particular cases.

## Large opposite-pair support

For a direction $i$, let $R_i$ be the support of $r_i$ in the folded five-cube. The [opposite-pair boundary bound](Matching-Squares.md#the-boundary-of-the-opposite-pairs) is
$$
                       2|R_i|+|\partial R_i|\le m.
$$
No direction can have $|R_i|\ge4$ at $m\le21$. Indeed the folded five-cube has 16 vertices, degree five, and adjacency eigenvalues $5,1,-3$ on the even characters of the five-cube. For $v=|R_i|$, its boundary is at least $4v(1-v/16)$. Thus $m\ge6v-v^2/4>21$ for $5\le v\le10$. At $v=4$, the boundary bound requires at least four internal edges. The folded five-cube is triangle-free, so the four vertices induce a cycle of length four. Its directions alternate between two axes: four unit vectors cannot sum to the all-ones vector in five coordinates, so they sum to zero before folding. Each of the three other directions supplies four boundary edges and hence at least four marks. The marks in direction $i$ contribute at least eight. At most one mark remains for the two cycle directions, contrary to (2).

If $|R_i|=3$ and the three vertices are independent, the boundary bound uses all 21 marks: six in direction $i$ and three in each other direction. In particular $S$ consists just of the lifts of these three vertices. Choose one representative as the origin and the other two at distance two from it. They differ at an even number of coordinates, and distance four would make them adjacent after folding. Hence they are at distance two from each other. Assign these three representatives the same center bit. Formula (3), even allowing duplication of all 15 horizontal marks, gives less than 32. Thus an independent opposite-pair triple cannot occur.

If $|R_i|=3$ induces a path and $S$ has no additional members, choose its middle vertex as the origin and lift the endpoints to two unit vectors. Their mutual distance is two, so the same center assignment applies. Again there are at most 15 horizontal marks. This excludes path triples with no extra marks in their axis.

## Scope of the reduction

At size at most 21 the projection excludes a direction with at most one mark, with two marks at distance one, four or five, or with an antipodal pair and a third mark at distance one from one end. Distances here are distances between the reduced vertices indexing the marks. The results include the case of a nonzero $r_c$ on that antipodal pair.

For two reduced vertices at distance two or three, choose their representatives at distance two and assign them the same bit. The four centers then have two cross pairs of distance three. Each cross pair can produce two doubly prescribed edges in each of three directions, for at most twelve altogether. Formula (3) excludes this case if at most six of these edges are singly marked. For an antipodal pair with a third mark at distance two from one end the same geometry applies, with one fewer horizontal mark. Formula (3) then excludes at most nine singly marked doubly prescribed edges. The remaining counts and the configurations of three marks without an antipodal pair require additional arguments; the two-slab reduction alone does not give the full six-dimensional bound.

## Removing a block of axes

The allocation also applies to a block $K$ of axes when at least two axes remain. The reduced vertices index fibers that are copies of the $K$-cube. Let $S$ be the reduced vertices whose fibers contain some mark on an axis of $K$, and put $T=S\cup\bar S$. Suppose one can assign opposite bits to antipodal members of $T$ with no square meeting two different bits of $T$. If the reduced dimension has lower bound $l$ and $m_H$ marks use axes outside $K$, then
$$
                            2^{|K|}l\le 2m_H.                  \tag{4}
$$

First rebase the constants to vanish on $K$. At a fiber over $y$ with $y$ or $\bar y$ outside $S$, all $r_i$ for $i\in K$ and all $a_{ij}$ for $i,j\in K$ vanish in both fibers. Since $D_jf_i+D_if_j=a_{ij}+D_ir_j$, the removed-axis list is a gradient on each fiber. Choose the potential on one fiber and reflect it to the other. The two gradients match under reflection since $r_i=\delta_i=0$. This even gauge makes the removed-axis functions vanish except possibly over $S\cap\bar S$.

For $i\in K$ and $j\notin K$, the identity $D_if_j=a_{ji}+D_jBf_i$ shows that $f_j$ is independent of the removed coordinates on every reduced edge avoiding $\bar S$. In fact the opposite square has no marked $i$-edge, and the opposite reduced edge has both endpoints outside $S$. Thus the horizontal lists can differ across fibers only on edges meeting $T$.

Index the projected lists by the $2^{|K|}$ choices $u$ of the removed bits. On a reduced edge meeting a center, take its horizontal label from slab $u$ if the center bit is zero and from slab $\bar u$ otherwise. Edges with no center have a common value in all slabs. On each reduced square, the horizontal labels through its centers come from the same slab, and those through the opposite square's centers come from the opposite slab. Therefore the projected $a$-tests on a square with centers equal the original tests in the corresponding physical slab. On a square without centers they are equal in all slabs. The same observations hold for $r$ on edges and their antipodes.

For each antipodal pair of choices $u,\bar u$, give both projections the union of the horizontal marks in the two physical slabs. The tests just calculated show that these marks suffice. This proves (4). If centers with opposite bits have distance at least four, there are no double prescriptions, so the [allocation rule above](#assigning-centers-to-opposite-slabs) gives $2^{|K|}l\le 3m_H/2$. In particular, for two removed axes of the six-cube whose marked fibers satisfy the square condition, six or more marks on the removed axes force at least 22 marks in all, using the [dimension-four bound](Matching-Squares.md#sharp-through-dimension-five) $l=8$.

## Passing to a neighboring matching

Re-pair the four points of two axes $i,j$ in each of the two crossed ways. Fix a square of the original cube on these axes. The four disjoint-set pairs used to form its $a_{ij}$ are the choices of an $i$-edge of that square and a $j$-edge of the opposite square. Each such pair of sites uses exactly two of the four points, one from each old pair. One crossed matching puts these two used points together and the other two together. In that matching the same sites are opposite edges on the new unused pair, and their $R$-entry is the corresponding $r$-bit. Exactly two of the four entries belong to each crossed matching. Thus $a_{ij}$ is the sum of these four new $r$-bits.

Each site in the transfer is retained before and after the switch, since it uses just one of the four points. A difference in the total retained misses comes from other sites, which can be priced by the [minimum-matching comparison](Cube-Extension.md#re-pairing-two-coordinates). In particular an interaction in a square requires a nonzero $r$ on one of the new pairs in at least one of the two neighboring matchings.

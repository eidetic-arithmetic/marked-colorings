# Rigidity of high geodesics on leaving three points fixed

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[The two endpoint palettes](Three-Spare-Paths.md#the-two-endpoint-palettes) · [Price three](Signing-Costs.md#three-is-the-strict-threshold)

Here high denotes the smaller palette, called small in the earlier three-pair calculation. We give the end calculation in this convention and derive a restriction on paths between sites. The case of the **same** two points at both ends is useful even when the paths would supply only $m-4$ exchanges between high entries.

Let $m=k+1\ge4$ and choose opposite high and low signs on complementary $m$-sets of $2m$ points. Suppose a fractional saving exists. Thus take complementary increasing palettes $P$ of total mass $2ms+3$, with mass at least $ks+1$ at each $k$-site and at most $ms+1$ at each high. As in [the critical pattern argument](Critical-Patterns.md#comparisons-and-forced-patterns), an edge has Hamming length at most $2s$ plus the color change. Every complementary geodesic therefore changes color at least three times, and every one changing three times has all edges tight with each name changing once. On its opposite-color edges the common face palette is the intersection of the endpoint palettes and has mass $ks+1$. Every high on such a geodesic has cap equality. Indeed some step preserves color since $m>3$. A tight same-color step gives both cap equalities after complementing if necessary, and across a tight opposite-color edge the endpoint sizes add to the total since both common faces have mass $ks+1$. Thus the equalities propagate.

## The statement

Write $m=r+3$ and partition the points into $R,S,A,B$ with respective sizes $r,r,3,3$. Suppose $R+A$ and $S+A$ are joined by an all-high Johnson geodesic. Throughout, plus between disjoint sets denotes union. Then for every two two-element sets $E,F\subset A+B$,
$$
   |P_{R+E}\cap P_{S+F}|\le |E\cap F|s
                \quad\text{if }E\cup F\not\subseteq A.            \tag{1}
$$
In contrast, when $E,F\subset A$ are distinct the intersection has mass exactly $s+1$. If $E=F\subset A$ the general upper bound is $2s+1$.

Consequently **every** shortest exchange path of $k$-sites from $R+E$ to $S+F$ in (1) must include a step whose union is low. Indeed for any step of sites with high union, the names lost have mass at most $ms+1-(ks+1)=s$. A path of $k-|E\cap F|$ such steps would leave mass at least $|E\cap F|s+1$ in common. This argument allows arbitrary intermediate sites.

In particular, for fixed $R,S$ at most one triple $A$ on the remaining six points admits the all-high geodesic in the hypothesis. For any other such triple, remove different points from that triple at opposite ends to form $E,F$, ensuring that their union is the whole other triple. The putative geodesic supplies the forbidden site path. In detail, use its first and last chosen sites and the common sites of consecutive geodesic entries. The resulting path has $r+1$ steps with exactly those high unions. Uniqueness also follows from the alternating colors at one end below. Indeed the parity table on all triples determines $A$. Any two choices giving the same table have symmetric difference meeting every triple evenly, hence having constant membership on the six points by exchanging one point at a time. The full set meets every triple oddly.

## The critical configurations at the ends

Use $U=R+A$, $V=S+A$. Every shortest three-step path from $U$ to $\bar V=R+B$ must have three color changes. Otherwise completing by the complement of the given high path gives a complementary geodesic changing color once. Similarly the three-step paths at $S$ from $V$ to $\bar U$ all change color three times. Thus with $T$ either $R$ or $S$, for $p\in A,q\in B$, all of
$$
 T+A,\quad W^T_{pq}=T+(A-p)+q,\quad
 Z^T_{pq}=T+p+(B-q),\quad T+B
$$
have signs high, low, high, low respectively. A path uses a $W^T_{pq}$ and a $Z^T_{p'q'}$ when $p\ne p'$ and $q\ne q'$. These are exactly the adjacent middle steps between those layers. Every such path and the given high path belong to cost-three geodesics, so the equalities above hold.

Separate names according to their two bits at $U,V$. A name whose two bits differ is constant on the whole three-step configuration at $R$, since its values at $U,\bar V$ agree and it can change at most once on each path. The configuration at $S$ has the opposite constant. Such a name is absent on every site of at least one end in (1).

Let $D$ consist of the names active at both $U,V$, and $G$ of the names absent at both. Since the given path is tight and each of its names changes at most once, its endpoint distance is $2rs$. Thus
$$
                         |D|=3s+1,\qquad |G|=3s+2.                 \tag{2}
$$
On each of the three-step configurations the $D$ names decrease and the $G$ names increase.

For $T=R,S$ define subsets of $D$ by
$$
               D^T_p=D\setminus P_{T+(A-p)}.
$$
These have mass $s$. Indeed the corresponding face at $T+A$ is tight on every first edge and names active at $T+A$ outside $D$ are constant one on this configuration. A $D$ name at $W^T_{pq}$ is present exactly when outside $D^T_p$. By complementation its presence at $Z^T_{pq}$ is equivalent to membership in $D^{T'}_p$, where $T'$ is the other end. Decrease on the middle steps gives
$$
                         D^R_p\cap D^S_{p'}=\varnothing
                                  \quad(p\ne p').                \tag{3}
$$

Next let $G^T_q$ be the $G$ names active at $W^T_{pq}$. This set is independent of $p$. In fact if such a name is active there, it is also active at all $Z^T_{p'q'}$ with $p'\ne p,q'\ne q$ by increase along the paths. Opposite-color equality then forces this name onto every common face $T+p'+q$ with $p'\ne p$. These faces together force all $W^T_{uq}$ by inclusion. By the exact first edge and the sizes of its high and low endpoints, $|G^T_q|=s+1$. Presence of a $G$ name at $Z^T_{pq}$ is equivalent to absence from $G^{T'}_q$, so
$$
                          G^R_q\cap G^S_{q'}=\varnothing
                                  \quad(q\ne q').                \tag{4}
$$
Two $W^T_{pq},W^T_{pq'}$ at fixed $p$ and different $q,q'$ are adjacent lows. They differ only on $G$. Their Hamming bound $2s$ thus gives $|G^T_q\cap G^T_{q'}|\ge1$. Using (4) on that intersection gives the strict improvement
$$
                              |G^R_q\cap G^S_q|\le s .              \tag{5}
$$

## The site comparisons

At $T+E$ the possible names in $D$ and $G$ have the following restrictions.
$$
\begin{array}{c|cc}
 E & D & G\\\hline
 A-p & D\setminus D^T_p & \varnothing\\
 \{p,q\},\ p\in A,\ q\in B & D^{T'}_p & G^T_q\\
 B-q & \bigcap_{a\in A}D^{T'}_a & G\setminus G^{T'}_q
\end{array}
$$
The first row is exact by definition. For the second row use inclusion in a $W^T_{aq}$ with $a\ne p$ and in a $Z^T_{pb}$ with $b\ne q$. For the last use inclusion in all $Z^T_{aq}$.

For a pure $A$ pair on each side, (2) and (3) give the stated equality for distinct pairs and the upper bound for equal pairs. When one pair is pure $A$ and the other mixed, only $D$ can contribute and its mass is at most $s$. Disjoint pairs need no calculation. For two mixed pairs, (3) gives at most $s$ in $D$ only if the $A$ point agrees, while (4) and (5) give at most $s$ in $G$ only if the $B$ point agrees. For a pure $B$ pair against a mixed pair, (3) forbids contributions in $D$. The $G$ contribution when the pairs meet is bounded by the difference of two distinct sets $G^T_q,G^T_{q'}$ at the same end, of mass at most $s$. Finally, for two pure $B$ pairs (3) again excludes $D$. The mass in $G$ is at most
$$
        3s+2-2(s+1)+|G^R_q\cap G^S_{q'}|,
$$
where $q,q'$ are the omitted points. This is $s$ for different omissions and at most $2s$ for the same omission. This proves (1).

When $E=F=A-p$, the exact overlap is
$$
           s+1+|D^R_p\cap D^S_p|.
$$
Thus even in this case an all-high-union site geodesic forces
$D^R_p=D^S_p$ up to null mass. All site lower bounds, high upper
bounds and one-step loss bounds on it are then tight. Indeed in either
direction the initial mass is at least $ks+1$, each loss is at most
$s$ and the required overlap uses the entire loss allowance. At each
step the two sites therefore have mass exactly $ks+1$, with union of
their palettes equal to the full palette on their high union.

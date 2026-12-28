# The cost of preserving color identities under rank contraction

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol found the fixed-pair examples behind the constructions. This draft develops the marked obstruction and its repair cost.

## What can be kept in a contraction

Let $n=2k+h$, $h\ge1$. A palette assigns names to $k$-sets, with each name supported on an intersecting family. Let $M=N\setminus\{x,y\}$. Call $k$-sets in $M$ bare and $(k-1)$-sets in $M$ rows. The [two-lift operation](Stahl-After-Five.md#2-contract-two-points-with-their-lists) keeps a bare occurrence $(T,c)$ compatible with every new occurrence $(A,c)$, meaning $T\cap A\ne\varnothing$. Even if we forget **all** the original sites involving $x$ or $y$, the exact list of candidates at $A$ is
$$
 L(A)=\{c:\text{ every bare site carrying }c\text{ meets }A\}.
$$
The only other conditions on the new supports are the demands and that each name be used on an intersecting family of rows. Indeed the union with its bare family is then intersecting and can be extended to a maximal intersecting family on $M$. Also every candidate at once can be made active on $A+x+y$ in an extension on $N$. All these larger sets meet one another and all sites involving a deleted point, and the bare tests are exactly the remaining tests.

For a fixed new assignment $Q$ with intersecting supports, the **minimum number of bare memberships to erase** for compatibility is exactly
$$
 \left|\bigcup_{A,\,c\in Q(A)}\{(T,c):T\subseteq M,\ |T|=k,\ c\in P(T),\ A\cap T=\varnothing\}\right|.             \tag{1}
$$
Every indicated occurrence must go, and deleting their union suffices. No demands are imposed on the bare layer after erasure. Lower bounds for (1) still apply if erased memberships must be replaced. This is the [simultaneous choice principle](../../../proof-discovery/Joint-Choices.md#the-finite-theorem) in a case where the forced deletions can be written directly.

One caveat about pruning the original lists. For a maximal intersecting family on the $k$-layer, every exclusive entry at $A+x$ has an actual same-side conflict. There is a witness disjoint from the missing $A+y$. It must meet $A+x$, so it is $B+x$ with $B$ disjoint from $A$. It too is exclusive. Conversely such a conflict forces exclusivity. Thus the [free choices](Link-Conflicts.md#a-test-without-choosing-the-bijections) need trimming or another change before they can even start on maximal lists.

## An exponential lower bound for every marking

**Theorem.** Fix $k\ge3$, $h=2$ and the pair $x,y$. There is an ordinary optimal four-coloring with all four classes having empty total intersection. Add any integral marking $e\ge0$ by adjoining $e_i$ distinct point stars at $i$, and put $W=e(N)$. For **every** marking $e'\ge0$ on $M$ with $e'(M)=W$, a rank $k-1$ coloring on the same palette with demands $1+e'(A)$ must erase at least
$$
 \begin{cases}
 (k+1)D/(2k^2) & k\text{ odd},\\
 D/(2k^2) & k\text{ even},
 \end{cases}
 \qquad
 D=\binom{k}{\lfloor(k-1)/2\rfloor}\binom{k}{\lceil(k-1)/2\rceil}
 (1+\mathbf 1_{\{k\ {\rm even}\}})                              \tag{2}
$$
bare memberships. This is $4^k/k^{O(1)}$ even allowing a complete redistribution of the old marks. The same lower bound holds if the original classes are enlarged. The ordinary optimum here is the Kneser chromatic number. There are $W+4$ names, **one more** than a saving. Thus this theorem tests a contraction rule without the saving hypothesis.

### Construction

Partition $M=R\sqcup B$ into two blocks of size $k$. Use names red, blue and two fillers $u,v$. Give $R$ red and $B$ blue. On every other bare site assign $u$ for a strict $R$ majority and $v$ for a strict $B$ majority. For even $k=2t$, choose $C_R\subset R,C_B\subset B$ of sizes $t-1,t$. On ties assign $u$ if the intersection with $C_R\cup C_B$ has odd size and $v$ otherwise. Complementation reverses this parity, so complementary bare sites always differ.

Give $A+x$ red if $A$ meets $R$ and $v$ otherwise. Give $A+y$ blue if $A$ meets $B$ and $u$ otherwise. Give $H+x+y$ red if $H$ meets $R$, blue otherwise. The latter choice is valid since $|H|=k-2\ge1$. Every bare site of $u$ has at least two points of $R$, so it meets any row contained in $R$, and likewise for $v$ and $B$. These are all required intersections. Red and blue have no common point within their respective supports, as seen from their bare witnesses and the one-anchor choices. The mixed sites with $k-1$ points in one block already give empty total intersection for the corresponding filler.

### The simultaneous count

For $L\ge2r$, any intersecting family of cyclic intervals of length $r$ on $L$ points has size at most $r$. Fix a member starting at $0$. The other possible starts pair as $s,s-r$ for $1\le s<r$, with disjoint intervals in each pair.

Put $r=k-1$. Use **all** cyclic orders alternating between $R$ and $B$. Each has $2k$ rows of length $r$. Their total demand is $2k+rW$ because each point belongs to $r$ rows. Red, blue and the $W$ point names can supply at most $r(W+2)$ by the interval bound. Thus at least **two** filler occurrences are needed on each circle, whatever the allocation and however the point names are reused.

Call a row balanced if its two block sizes differ by at most one. There are $D$ such rows and they are precisely the possible windows. For odd $k=2t+1$ the complement of a balanced row has $t+1$ points of each block. Deleting one point gives $t+1$ bare witnesses of each filler disjoint from the row. Neither filler is in $L(A)$.

For even $k=2t$, suppose the complement has $t+1$ points of $R$ and $t$ of $B$. Deleting a $B$ point gives a mixed strict majority for $u$. Deleting an $R$ point gives both tie parities as that point varies, unless the $t+1$ available $R$ points are exactly $R\setminus C_R$. The exception requires $A\cap R=C_R$. With the blocks reversed, the $t+1$ available $B$ points always meet both halves of $B$. Thus at most one filler can be licensed in the exceptional case, and none elsewhere. On any alternating circle the $k$ windows with $t-1$ points of $R$ realize distinct consecutive $(t-1)$-subsets in the cyclic order of $R$. There is at most **one** exceptional window.

Consequently at least two previously forbidden filler occurrences per circle for odd $k$, or one for even $k$, must be made available. A uniform alternating circle contains each balanced row with probability $2k/D$, by permutation symmetry within blocks and equal counts of the two types when $k$ is even. Hence at least $D/k$ or $D/(2k)$ distinct row-filler pairs respectively must become available. Each requires erasing at least $(k+1)/2$ or one bare memberships respectively. One erased membership can help at most $k$ such pairs, since a bare site has just $k$ disjoint rows. This gives (2).

### Larger widths

In width $h>2$ add $h-2$ points with new names. Give a site meeting these points the name of its first such point, retaining the old coloring elsewhere. Add arbitrary stars as before. The bound (2) still holds when $e'(M_0)\ge e(M_0)+e_x+e_y$ on the old $2k$ points $M_0$. This includes contracting an unmarked pair with unchanged marks elsewhere. On the old circles count only the old point names and the two old colors red and blue in the capacity bound. Each new point name, including any star added there, has $\binom{k+1}{2}$ disjoint bare witnesses at a balanced row, using just its center and $k-1$ old points. Each such witness can help at most $\binom{k+1}{2}$ old rows. Their erasure cost per new occurrence after double counting is at least one, enough for the proof. No conclusion here covers transferring arbitrary mass onto the extra points.

## Width one

For $k\ge4$, $r=k-1$ and $|M|=2r+1$, take two $r$-sets $A_0,B_0$ meeting just once. Give $M\setminus A_0$ red, $M\setminus B_0$ blue and all other bare sites green. Use red on $A+x$ except green for $A=A_0$, and blue on $A+y$ except green for $A=B_0$. On a site containing both anchors choose red or blue whose bare witness meets the remaining $r-1$ points. This is possible since $r-1\ge2$. The green exceptions meet each other and every green bare site. All bare sites meet each other. Again every class has empty total intersection.

After any addition and redistribution of marks, each cyclic order needs at least one green occurrence on its $r$-windows by the same capacity calculation with $2r+1$ windows. Only $A_0,B_0$ are licensed without erasure. Every other row requires deleting its own unique disjoint green bare site. Averaging over all cyclic orders gives a lower bound of
$$
                   \binom{2r+1}{r}/(2r+1)-2.
$$

## What this leaves open

The two lifts, every rewiring of their matchings, and even all the lists $L(A)$ together can fail at a prescribed pair in an ordinary optimum. The obstruction already survives arbitrary extra stars. An induction can still use a pair selected from the coloring, exploit the missing name in a saving, or change many bare memberships in one operation. For an actual first failure the key question is what forces the simultaneous obstructions **at different pairs** to interfere.

[Replay](bare_contraction.py) constructs the full color classes, tests disjointness and empty total intersection, and counts bare witnesses directly. It checks the circle argument by exact interval calculations in small instances. Run `python3 -B bare_contraction.py` in this directory.

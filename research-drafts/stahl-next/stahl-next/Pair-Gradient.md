# Differences at two points alone suffice

**Jason Gray and Nick Etz**

Research and drafting assisted by OpenAI models.

[Two-step transport](Two-Step-Transport.md) · [Central component](Core-Transport.md#the-central-high-component-always-exists) · [Signing costs](Signing-Costs.md#three-is-the-strict-threshold)

Let $m=k+1\ge3$. Sign the $m$-sets of $2m$ points high and low with opposite signs at complements. Write $\mathcal H,\mathcal L$ for the central high and low components. Use increasing complementary palettes of mass $2ms+3$ with site demand $ks+1$ and high cap $ms+1$.

Keep the middle palettes fixed and give each site $K$ the intersection of **all** middle palettes above it. This can only increase the site mass and preserves disjointness. Indeed two disjoint sites extend to complementary middle sets. For one name write $f(X)$ for its bit, call bit one active and put
$$
                         n_i(X)=f(X)-f(X-i)\qquad(i\in X).
$$
Thus $n_i(X)=1$ means the name is active at $X$ but missing from the indicated face. We use saturation at the sites only in the direction that if all middle supersets are active then the site is active.

**Theorem.** For any name common at a high endpoint of a central mixed edge, at least one of the following equations fails.
$$
             n_i(X)-n_j(X)=n_i(T)-n_j(T)
         \qquad\text{for highs }X,T\text{ with } X\cap T=\{i,j\},
                         \quad X\in\mathcal H.                     \tag{1}
$$
Such names have mass at least one at each such endpoint. There is no one-point hypothesis. In particular for each $i,j$ take the graph on highs containing these points, adjacent when meeting in just this pair. It suffices for a contradiction that each edge with at least one central endpoint have its ends connected by a walk of tight comparisons in that graph. The walk may leave the central component. After deleting $i,j$ this is an induced disjointness graph on $(m-2)$-sets of $2m-2$ points.

Indeed write $s$ as above, $\tau_X=ms+1-|P_X|$ and $D$ for Hamming distance. If $D(P_X,P_{\bar T})=4s+1$, the identity in (1) holds, also for noncentral highs. Disjointness of $X-i,T-j$ gives
$$
                       f(X)f(T)\le n_i(X)+n_j(T).
$$
The mass on the left is $2s-(\tau_X+\tau_T)/2$, while that on the right is at most $2s-\tau_X-\tau_T$. Thus equality holds almost everywhere. Interchange $i,j$ and subtract. This argument applies after saturation. Equality of the two differences propagates on walks. One may also derive (1) using linear combinations over **any field, including characteristic two**, as proved below.

## Two consequences of the difference equation

Assume (1). Work with a name satisfying all the equations. At a low $Z$ use the array
$$
                D_{a,p}=Z-a+p\qquad(a\in Z,\ p\notin Z)
$$
and call a row isolated when all its entries are high.

First suppose $Y\in\mathcal H$ and $L=Y-u+v$ is low and active. If $n_u(Y)=1$ and $n_j(Y)=0$ for $j\in Y-u$, then
$$
                      L-j+r\text{ is high}
                         \qquad(r\notin L+u).                     \tag{2}
$$
Otherwise $T=\overline{L-j+r}$ is high and meets $Y$ in $u,j$. Equation (1) forces $n_u(T)=1$, $n_j(T)=0$, so $T-j$ is active. This site is disjoint from $L$. Notice that (2) by itself does not cover $r=u$.

Next fix a low $Z$ that is active and distinct $b,u\in Z$. Write
$$
          z_p=f(Z-b-u+p),\qquad F_{pq}=Z-b-u+p+q\quad(p\ne q)
$$
with column indices outside $Z$. Assume $D_{b,p}\in\mathcal H$, $f(Z-b)=1$ and $z_p=0$. Assume also that $\bar Z$ is central or row $b$ is isolated. Then
$$
          \text{if any } z_q=1,\quad z_r=1\text{ for all }r\ne p.   \tag{3}
$$
Indeed $F_{pq}$ is active and must be low. If high it is central by adjacency to $D_{b,p}$ and meets $\bar Z$ in $p,q$. As $\bar Z$ is inactive, (1) would give $z_p=z_q$. Since $n_u(D_{b,p})=1$ and $n_p(D_{b,p})=0$, apply (2) with $Y=D_{b,p}$ and $L=F_{pq}$ to obtain $F_{qr}$ high for every $r\notin\{p,q\}$. Whenever $\bar Z$ is central, (1) with this inactive set gives $z_r=z_q$. The same is true if the row $b$ is isolated, since then $F_{qr}$ is adjacent to $D_{b,q}$ which belongs to $\mathcal H$.

Under the same hypotheses, if in addition $D_{u,p}$ is active, then
$$
                         z_q=0\quad\text{for every }q.             \tag{4}
$$
Otherwise (3) forces every $F_{pq}$ active for $q\ne p$. Together with $D_{b,p}$ and $D_{u,p}$ these are all supersets of the site whose bit is $z_p$. This contradicts saturation.

## A mixed edge near a common name

Call a name common at $X$ when all faces of $X$ are active. In that case it is active at $X$ and all its neighbors.

Let $X\in\mathcal H$ carry the name in common, and let $Y$ high and $Z$ low be adjacent to one another and both adjacent to $X$. Then $Y\cap Z$ is active. This is automatic if that site lies in $X$. Otherwise write $X=D_{a,p}$, $Y=D_{b,p}$ at $Z$, $a\ne b$. If $Z-b$ were inactive then $n_p(Y)=1$, $n_a(Y)=0$, the second by commonness at $X$. Thus (2) makes row $a$ isolated, using also the known high $D_{a,p}$ for the exceptional column. In particular it is central throughout.

Use $z_q=f(Z-a-b+q)$, with $z_p=1$. The face $Z-a$ is active. If some $z_q=0$, then (3), applied in row $a$ at column $q$, gives $z_r=1$ for any third column $r$. Now $F_{qr}=Z-a-b+q+r$ is active and must be low, since the inactive $\bar Z$ and the central high $F_{qr}$ would otherwise force $z_q=z_r$. But then $\bar F_{qr}$ is an inactive high meeting $Y$ in $p,a$, contrary to $n_p(Y)-n_a(Y)=1$. So all $z_q=1$. All $D_{b,q}$ are therefore active, which together with activity at $Z$ gives $f(Z-b)=1$ by saturation. This proves the claim, also for noncentral $Z$.

## An obstruction in one column

At an active $Z\in\mathcal L$ suppose a whole column $p$ is active, with $f(Z-u)=1$ for each of its high entries $D_{u,p}$. Suppose further that two central highs $D_{b,p},D_{i,p}$ in that column have their common face inactive.

Then rows $b,i$ are isolated. Otherwise, for example, $D_{b,q}$ is low for some $q\ne p$. Its complementary high $T$ meets $D_{i,p}$ in $p,b$. There $n_p(D_{i,p})-n_b(D_{i,p})=-1$, whereas $n_p(T)=f(T)$ since $T-p$ misses the active $D_{b,p}$. This contradicts (1). Interchange $b,i$ for the other row. Both rows are central throughout and by (4) the missing face in rows $b,i$ persists in **every** column.

All neighbors of $Z$ are active. This holds on a row $u$ with $D_{u,p}$ high, by the assumed activity of $Z-u$. Otherwise $D_{u,p}$ is low and active. Its complementary high is inactive and meets $D_{b,q}$ in $u,q$ for every $q\ne p$. By (1), $n_u(D_{b,q})=n_q(D_{b,q})=0$, since $Z-b$ is active. The face $Z-b-u+q$ forces $D_{u,q}$ active as well. Hence by saturation all sites $Z-u$ are now active.

Consider a neighboring low set $Z'=Z-c+q$. Necessarily $c$ differs from $b,i$. In its column indexed by $c$ the entries are $Z$ and the $D_{u,q}$ with $u\ne c$. They are active. The entries in rows $b,i$ are central highs and have their common face missing. It remains to check activity of $Z'-u$ whenever $D_{u,q}$ is high. Such a high is central by adjacency to $D_{b,q}$.

Suppose to the contrary that $z_q=f(Z-c-u+q)=0$. Since all neighbors of $Z$ and all its faces are active, (4) in row $u$ gives $z_r=0$ in every column. For $r\ne q$ the entry $D_{u,r}$ must be low, since if high it would meet the inactive $\bar Z'$ in $c,r$ and (1) would force $z_r=1$ from $f(Z-u)=1$. On the other hand (2) applied to $Y=D_{u,q}$ and $L=Z'$ with missing direction $c$ and nonmissing direction $q$ forces $D_{c,r}$ high for every $r\ne q$. Choose distinct $r,t$ outside $Z$ both different from $q$. The high $D_{c,t}$ meets the inactive high $\overline{D_{u,r}}$ in $u,t$. By (1) and $f(Z-c)=1$ this forces $z_t=1$, a contradiction.

Thus the obstruction at $Z$ propagates to every low neighbor. Connectedness makes all of $\mathcal L$ and all its neighbors active, impossible because for a central mixed edge $X,Z$ this would include both $X$ and $\bar X$.

## Finishing on the central interface

Suppose the name is common at $X\in\mathcal H$ and $Y\in\mathcal H$ is adjacent with common low neighbor $Z\in\mathcal L$. It is common at $Y$ too. For a triangle $X=K+a,Y=K+b,Z=K+c$, each face $Y-i$ with $i\in K$ lies also in $W=K-i+a+b$. If $W$ is low, the mixed-edge claim applies to $Y,W$ near $X$. If high, $W$ meets the inactive high $\bar Z$ in $a,b$. Its two faces toward $X,Y$ have equal bits by (1). The first is active, so the second is active too.

Otherwise $X=D_{a,p},Y=D_{b,p}$ at $Z$. Every entry of column $p$ is active, and its high entries $D_{u,p}$ have $f(Z-u)=1$ by the mixed-edge claim or commonness at $X$. Any missing face at $Y$ must be shared with another column entry $D_{i,p}$. This cannot be low by the mixed-edge claim, so we would have just the impossible obstruction.

The central mixed edges are connected by moves through triangles. Indeed one may close any two of them into a walk through paths in $\mathcal H$ and $\mathcal L$. Since Johnson cycles are sums of triangles modulo two, and each triangle has zero or two central edges, those edges must belong to the same component for such moves. Follow the high endpoints on a triangle walk from one central edge $X,Z$ to its complementary edge. A common name at $X$ would be common at $\bar Z$ and active at $Z$, impossible. Yet the common names at $X$ have mass at least
$$
            |P_X|-m(|P_X|-ks-1)\ge 1 .
$$
This contradiction proves the theorem.

## A binary span suffices

Use one coordinate per site. For each pair of highs $X,T$ meeting just in $i,j$ form the binary vector
$$
               v_{XT}=e_{X-i}+e_{X-j}+e_{T-i}+e_{T-j}.
$$
Its scalar product with the site bits of $f$ is the difference in (1) reduced modulo two. This detects every failure because the two differences individually lie in $\{-1,0,1\}$, and they cannot be $1,-1$ in either order since opposite faces $X-i,T-j$ and $X-j,T-i$ are disjoint. Thus it is enough that all required vectors belong to the binary span of the vectors of tight comparisons. This criterion also works with the signed differences over every field, since in the required equations the difference of the two readings can only be $-1,0,1$.

Consequently, in a saving there is a binary linear functional supported on the sites whose evaluation cuts out a nonempty set of comparisons, containing a required comparison but containing no tight comparison. Its site coefficients can in fact be taken to be the bits of any positive-mass name common at a central high end. This permits cancellation **between different point pairs** in addition to the graph rerouting at a fixed pair.

## The resulting cut obstruction

Let $G_{ij}$ denote the disjointness graph in the theorem, with a fixed orientation of the point pair for notation. On a vertex $X$ its difference for a name is
$$
                    g_{ij}(X)=f(X-j)-f(X-i).
$$
Adjacent differences cannot be $1,-1$ in either order, by disjointness of opposite faces. If a name violates (1), then for some pair $i,j$ one of the level sets $g_{ij}=1$ or $g_{ij}=-1$ cuts a required edge. Every edge of this cut has a nonzero difference between its readings. For a common name at any chosen starting high of the central interface, at least one such cut is required.

In particular, in any saving there are a pair $i,j$ and a cut of $G_{ij}$ separating two adjacent vertices, at least one central, such that **every crossing edge** $X,T$ satisfies the following.

* Its comparison to the opposite high reading has strict slack $E_{XT}=4s+1-D(P_X,P_{\bar T})>0$.
* Every shortest path between $X$ and $T$ changes color at least four times.

For the first assertion choose a name of a positive mass pattern, possible since the set of middle bits is finite and the starting list has positive mass. For the second, a path changing color at most twice would complete with two more steps to a complementary geodesic changing color one or three times. One change is impossible and three would force $E_{XT}=0$. The same argument excludes all the crossing edges from the union of equality supports of arbitrary signed comparison systems with the prescribed pair prices.

For nonnegative weights $w$ on the edges of the $G_{ij}$, let $\lambda$ be the least cut weight in any one graph over cuts separating the endpoints of some required edge in that graph. Then
$$
                        \sum_{ij}\sum_{XT\in G_{ij}} w_{XT} E_{XT}
                                      \ \ge\ \lambda .            \tag{5}
$$
Indeed $|g_{ij}(X)-g_{ij}(T)|$ is bounded by the sum of the two nonnegative errors in the product inequalities used to prove (1). Those errors have total mass at most $E_{XT}$ by the same calculation without equality. Sum over all common names at the starting high. A stronger right side is $\lambda$ times the union mass of the common lists on the central high ends, since each name in the union must violate some equation by starting there. In particular one may multiply by the number of such starts taken with pairwise intersection at most two, since their common lists are disjoint.

The weighted sum in (5) is at most $W-3R$ whenever the weights are supplied by part of a signed comparison system with all point assignments minimizing at $R$, and with total price $W$ for the target. Use the indicated comparisons as disagreement requests of price one and charge any other comparison its shortest-path price. Indeed summing the minimum payments over the names gives the bound, exactly as in the [central transport test](Core-Transport.md#a-strengthening-of-the-signed-cost-test). Thus $W<3R+\lambda$ excludes the saving even off equality. The quantity $\lambda$ is obtainable by ordinary minimum cuts.

### A weighted binary test

One can combine the cuts from different pairs in a single test.
Use the binary rows above for all high pairs meeting twice. Let
$\mathcal R$ be the required rows, those with at least one endpoint
in $\mathcal H$. Let $\mu$ be the mass of the union of the common
lists on the high ends of the central mixed edges. If deleting rows
of total weight less than $\lambda$ always leaves the required
rows in the binary span of what remains, then
$$
                    \sum_e w_e\varepsilon_e\ge\lambda\mu,           \tag{6}
$$
using the [reduced slacks](Two-Step-Transport.md#charging-a-system-of-conservation-equations)
after site saturation. Indeed the rows failed by any one name in
this union must have weight at least $\lambda$. Otherwise the name
annihilates the remaining rows and therefore all required rows.
Integrate the violation bits and use (7) of that calculation.
For a fixed $\lambda$ the span hypothesis includes the cut-capacity
condition of (5), since differences telescope along surviving paths.
There is no division by the number of different paths using a row.

[The finite check](interface_check.py) enumerates every middle
signing of a six-point set, up to simultaneous target reversal,
and every antipodal bit of a name on that layer. It forms the
saturated sites and tests the binary assertion on every name common
at some high end of a central edge. There are 5,100 such target and
name combinations. The proof above works in every rank.

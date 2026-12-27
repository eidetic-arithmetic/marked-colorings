# A matching cut for profile 5111

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

In a proper four-coloring of the five-sets of twelve points
use [rainbow four-sets and reversible transitions](Separated-Four.md#the-test).
Profile $5111$ means that one of the four colors occurs five
times on extensions and each of the others once.

**A connected nonbipartite component consisting of members
of profile $5111$ is the whole four-layer of nine points,
with each outside point representing its own fixed color.**
In particular every color is used on at least 126 sites.
The nonbipartite hypothesis holds for every component of
odd interlacing parity. There is no condition on the
profiles in other components.

The proof also gives a local alternative for mixed components.
If a connected nonbipartite component contains a $5111$
member, then either the conclusion holds or there is an
edge between such a member and a different profile.
The argument below identifies the mechanism which rules out
an isolated region of $5111$ vertices when no such edge occurs.

## When the large color changes

Call the repeated color at $A$ its large color. Write $i$
for this color, $P$ for the five points extending $A$ in
color $i$, and $y_j$ for the other three points in their
respective colors $j\ne i$. The neighbors are exactly
$B_v=P-v$ for $v\in P$.

Assume the whole component has profile $5111$. At $B_v$
the four extensions by $A$ have a common color $h(v)$,
its large color, since the extensions by $v$ and the
three $y_j$ already use one of each. If $h(v)=j\ne i$,
returning with any $a\in A$ instead of $y_j$ gives
$D=A-a+y_j$. If $h(w)=k\notin\{i,j\}$, the two returns
with the same $a$ would force $A-a+y_j+y_k$ to have
colors $k$ and $j$. Thus $h$ takes values in $\{i,j\}$.

Let $d>0$ be the number of occurrences of $j$. At $D$ the
extension by $a$ has color $j$ and the other two singleton
points keep their colors. For $w\in P$, the site $D+w$
has color $i$ if $h(w)=j$, by the return just given. It
has color $j$ if $h(w)=i$, by returning through $B_w$
using $a$ instead of $w$ and keeping $y_j$. Thus $D$ has
counts $d,6-d,1,1$ in this color order. Consequently
$d=1$ or $5$.

If $d=5$, every $B_v$ has exactly the five four-subsets of
$A+y_j$ as its neighbors. Each of those has degree five
as well, giving a closed complete bipartite component. We
conclude that **at every vertex at most one edge changes
the large color**.

## A cut of the odd graph

For a fixed starting vertex $A$ put $S=A\cup P$. Consider
the graph on the 126 four-sets of $S$ with disjointness
as adjacency. Let $\mathcal X$ be the members of our
component in this graph whose extensions by all five
remaining points of $S$ have color $i$. This includes $A$.

Every graph neighbor of a member of $\mathcal X$ is a
rainbow neighbor. If the large color stays $i$ then the
neighbor belongs to $\mathcal X$, since its four extensions
by the starting member and its fifth extension within $S$
have that color. Thus every edge of the cut of $\mathcal X$
is a transition changing large color. The cut is a matching.

In this graph a nontrivial matching cut must have 63 vertices
on each side and every vertex on a cut edge. Here is the
spectral calculation. Let $V_j$ be spanned by the indicators
$u_D(X)=[D\subseteq X]$ for $|D|=j$. These spaces are nested
by summing over extensions, and $V_4$ is the whole space.
For the adjacency operator $K$,
$$
            K u_D=(5-j)\sum_{E\subseteq D}(-1)^{|E|}u_E ,
$$
by counting disjoint neighbors containing $D$. By symmetry
the eigenvalue on $V_j\cap V_{j-1}^\perp$ is
$(-1)^j(5-j)$, so the largest eigenvalue off constants is
at most three. For a smaller side of size $b>0$, applying
$5I-K$ to its indicator gives a quadratic form equal
to the cut size and at least $2b(1-b/126)$. A matching
allows at most $b$, proving the assertion.

## Why equality in the cut bound is impossible

Suppose $X\in\mathcal X$ and $B\notin\mathcal X$ are
disjoint in $S$, and let $v$ be the remaining point.
For every $a\in X$ the site $B+a$ has the new large color
at $B$. Thus **none of its four-subsets belongs to**
$\mathcal X$. But the vertex $X-a+v$ has as its neighbors
exactly those four-subsets. It cannot belong to $\mathcal X$
since it would have five cut edges, and if outside it has
none. This contradicts the required equality.

Thus $\mathcal X$ is the entire layer. All transitions from
it stay in this layer. The outside representatives keep their
colors along every transition, hence throughout by connectedness.
The large color occupies all 126 five-sets of $S$ and each
other color all 126 extensions by its outside point.

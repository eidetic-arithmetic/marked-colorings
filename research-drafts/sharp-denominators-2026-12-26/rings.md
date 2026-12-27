# Changing the ratio with three circles

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

In the change-of-ratio construction in Section 6 of Jason Gray's
*The Arithmetic of Optimal Multicoloring*, a copy of the Kneser graph
on the $k$-subsets of $[p]$ is used at every vertex. We can replace
the $\binom pk$ vertices per copy by $3p$. In particular, the cost
of prescribing gaps is polynomial in the ratio parameters even near two.

## Theorem 1. Linear cost in the numerator

Let $p,k$ be coprime positive integers with $p>2k$. For a connected
nonempty graph $F$ there is a connected graph $L$ on $3p|V(F)|$ vertices,
of maximum degree at most $3p(1+\Delta(F))-1$, such that
$$
 \chi_f(L)\ge p/k,\qquad
 \chi_{kt}(L)=pt\iff\chi_t(F)\le3t,\qquad
 \chi_{kt}(L)\le pt+1\quad\text{if }\chi_t(F)\le3t+1 .
$$
The construction works for every $t$ with no change of graph. The
bandwidth satisfies $\operatorname{bw}(L)+1\le3p(\operatorname{bw}(F)+1)$.

### What a circle forces

Use $p$ vertices indexed by the cyclic intervals
$I_i=[i,i+k)$ modulo $p$, adjacent when disjoint. This graph is
connected since differences $k$ and $k+1$ are edges. In any coloring
a symbol occurs on at most $k$ vertices. Given one occurrence at $i$,
the others are among $i+j$ and $i+j-k$ for $1\le j<k$, with at most
one occurrence per pair. At equality the positive choices are an
initial segment. Indeed a negative choice followed by a positive one
would give a difference of $k+1$. Thus the occurrences are exactly the
intervals containing a fixed position.

A $(pt:kt)$-coloring has every symbol at equality, by counting. It
partitions the symbols into bins by the fixed position. Each vertex
receives the union of the $k$ bins on its interval. Successive interval
sizes agree, making bin sizes invariant under translation by $k$.
Coprimality makes each size $t$. The same counting bound gives the
fractional lower bound.

One can require any other vertex to agree with a given interval vertex
in a tight coloring. Join it to every vertex of that circle disjoint
from the interval. Those neighbors cover the complement, since every
position outside the interval belongs to some interval in its complement.
In lifting colorings, equal sets satisfy all these edges even with spare
symbols. Call this an equality below.

### Two readings and a check

At each vertex of $F$ use circles $A,A',B$. In $A,A'$ the first three
positions $0,1,2$ are active. The exterior is the string $3,\dots,p-1$.
Use equality of corresponding intervals entirely in the exterior between
$A$ and $A'$, and between the $A$ circles across edges of $F$. These
intervals cover the exterior because $p-3\ge k$ unless $p=3,k=1$, in
which case it is empty. Thus the union $O$ of exterior bins is common
and the remaining palette $P$ has size $3t$.

Write $X$ and $Y'$ for the vertices in $A$ whose intervals end at
position $0$ and start at position $2$ respectively. Use $X'$ and $Y$
at those same positions in $A'$. Each of the four sets contains exactly
$t$ active symbols. The pairs $X,Y'$ and $X',Y$ are disjoint in their
own circles. Add the edge $X'Y'$. In $B$ impose equalities of $X,Y$
to the intervals starting at $0,k-1$, respectively. These intervals
intersect in just one position. Therefore
$$
                       |X\cap Y|=t .
$$

We claim that $X$ and $X'$ agree on $O$. At $p=2k+1$ the exterior
has size $2(k-1)t$. Both sets there have size $(k-1)t$ and avoid
$Y'$, also of exterior size $(k-1)t$. For $p\ge2k+2$, in each circle
the exterior outside its first reading is the interval of positions
$3,\dots,p-k$, of length $p-k-2\ge k$. This interval is covered by
whole exterior intervals, whose unions are shared. This proves the claim.

Thus $X\cap Y$ is disjoint from $O$, since $X'$ avoids $Y$. The two
readings meet $P$ in the very same $t$-set. For each edge $uv$ add
the conflict $X_uY_v$ (one may also use $X_vY_u$). The shared
$t$-sets now give the required coloring of $F$ on $P$.

### Lifting

Use a global active palette of $3t$ or $3t+1$ symbols and $p-3$
additional fixed exterior bins of size $t$. At each vertex put its
given $t$-set in the first active bin, completing with two other disjoint
bins $D,E$ from the active palette. Write $C$ for the given set.
Use the orders $C,D,E$ and $D,E,C$ for the three active bins in $A,A'$,
with identical exterior. Then the extra conflict $X'Y'$ sees $D,E$,
and every conflict between copies sees disjoint given sets. The two
exterior ends are disjoint since $p-3\ge2(k-1)$. Thus $X,Y$ intersect
in exactly $C$. Complete $B$ using $X\setminus Y$, then $C$, then
$Y\setminus X$ for the first $2k-1$ bins, filling its remaining
bins arbitrarily from the unused symbols. Any extra symbol can be
left unused locally. This proves the lift. Every copy is connected by
the equalities, and conflicts connect adjacent copies. The size, degree
and bandwidth estimates follow by ordering the copies consecutively.

## Corollary 2. A finite last gap at every rational ratio above two

For fixed reduced $p/k>2$ the largest finite last gap in $t$ on
graphs of order at most $N$ with $\chi_f=p/k$ is
$\exp(\Theta_{p,k}(N\log N))$, already on connected graphs of maximum
degree at most $15p-1$. The lower bound uses
[the consecutive generators](periods.md#theorem-2-the-bound-can-be-exact)
with Theorem 1. It gives the formula
$$
     \chi_{kt}=pt+\mathbf1_{\{t\bmod q>\lfloor t/q\rfloor\}}
$$
at cost $O(p(1+\log q/\log\log q))$. For the upper bound the gcd of
tight orders is $k$ when only finitely many grid orders fail. Apply
[the period bound](periods.md#theorem-1-exact-onset-bound-and-least-period).

## Theorem 3. Exact prices between the grid points

For every nonzero additive submonoid $S$ of the nonnegative integers
and every reduced $p/k>2$, there is a connected graph $L$ with
$\chi_f(L)=p/k$ and maximum degree at most $15p-1$ satisfying, **at every
physical fold**,
$$
 \chi_s(L)=\lceil ps/k\rceil+
              \mathbf1_{\{k\mid s,\ s/k\notin S\}} .
$$
Use the degree-four graph $F$ with prices $3t+\mathbf1_{\{t\notin S\}}$
from the one-spare realization. Take the very same three circles as
in Theorem 1. The off-grid conclusion holds for any input with a
$(3t+1:t)$-coloring at $t=\lfloor s/k\rfloor$, even if $t=0$.
It answers the question about the other residue classes in the last
section of the companion.

### A single transition pays for the spare symbol

Write $s=kt+r$ with $0<r<k$ and $a=\lceil pr/k\rceil$. Then
$1\le a<p$. Take a cyclic binary sequence of length $p$ and weight $a$
given by the successive increments of $\lfloor ia/p\rfloor$. Every
$k$ consecutive positions have sum at least $\lfloor ka/p\rfloor\ge r$.
Rotate the sequence to start with $0,1,e$ for $e\in\{0,1\}$, possible
since both bits occur. Increase the size of bin $i$ from $t$ to $t+1$
at each one. Any interval vertex can be trimmed to $s$ symbols.

Use identical exterior bins at all vertices of $F$. This leaves
$3t+1+e$ active symbols. Take a $(3t+1:t)$-coloring of $F$ on the
first $3t+1$, reserving the set $J$ of $e$ extra symbols. At one
vertex write $C$ for its given $t$-set, and divide the remainder
of the first $3t+1$ into $D,E$ of sizes $t,t+1$. Select $z\in E$.
Use the following three bins in the two circles.

| circle | first | middle | last |
|---|---|---|---|
| $A$ | $C$ | $D\cup\{z\}$ | $(E\setminus\{z\})\cup J$ |
| $A'$ | $D$ | $E$ | $C\cup J$ |

Thus $X'$ and $Y'$ avoid each other. The inter-copy conflict sees
$C_u$ against $C_v\cup J$, so it is respected. In both $X$ and $Y$
keep all of $C$ when trimming, giving intersection exactly $t$.
The exterior unions in the two sets are disjoint. Whole exterior
intervals can be trimmed consistently worldwide.

In the check circle rotate the binary sequence so its position $k-1$
is a zero. The intervals starting at $0$ and $k-1$ overlap in one bin
of size $t$. Trim both to $s$ retaining that bin, and trim the remaining
intervals arbitrarily. Permute the palette to send the two distinguished
sets to the prescribed pair $X,Y$. This is possible since both pairs
have sizes $s,s$ with intersection $t$. All equality edges now hold.
The circular lower bound gives equality at the rounded price.

## Theorem 4. Simultaneous marked transfer

For each input vertex $v$ take the two output marks $X_v,Y_v$ above.
Add one conflict per nonroot vertex, without changing any of the size,
degree or bandwidth estimates. In every tight $(pt:kt)$-coloring there
is a single subpalette $P$ of size $3t$ and a $(3t:t)$-coloring
$(C_v)$ of $F$ on it such that **simultaneously for all ordered pairs**
$$
                       X_v\cap Y_w=C_v\cap C_w .
$$
Conversely every such coloring of $F$ lifts with these same equalities
up to a single injection of its palette. The converse holds in the
one-spare and off-grid lifts as well, with $3t+1$ input symbols.

Choose a spanning tree directed toward the root. For a nonroot vertex
$v$ with parent $w$ impose the conflict $X'_v Y_w$. For the lift choose
$D_v$ disjoint from $C_v\cup C_w$. At least $t$ symbols are available.
Do the rest as above, protecting $C_v$ in the two readings. In
particular the symbol reserved at position 2, when present, cannot
contribute to the intersection with a first reading.

For restriction, the exterior part of $X'_v$ is the same for every
$v$. When $p\ge2k+2$ this follows from the common whole exterior
intervals. When $p=2k+1$ the exterior parts of $X'_v$ and $X'_w$
both miss $Y_w$ and have half the exterior size. The tree gives
the assertion. By the argument of Theorem 1 the exterior parts of
$X_v$ and $X'_v$ agree. Hence no exterior symbol can occur in any
$X_v\cap Y_w$. Both readings have active part $C_v$ at $v$.

In particular put an anchor on $Y_a$ and any number of outputs on
$X_{b_i}$. The exact word on the $kt$ anchor symbols is an input
word on $t$ symbols together with $(k-1)t$ empty letters. This keeps
the counts with no rescaling at each grid order. On dividing by the
fold size, it divides the joint frequencies by $k$. For exact unit coverage on the input marks, the full real
law transforms by mixing weight $1/k$ of the input law with weight
$1-1/k$ of the empty letter. This follows by the integral decomposition
of weight-three input colorings and weight-$p/k$ output colorings.
Any excess coverage away from the input marks can be trimmed. Every
vertex of every frame has exact
coverage at the lower bound. Thus the transformation preserves even
the dependence of simultaneous marked tests.

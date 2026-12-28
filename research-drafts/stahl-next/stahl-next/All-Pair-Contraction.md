# Every pair can require exponentially many changes of color memberships

**Jason Gray and Nick Etz**

Research and writing assisted by OpenAI models. Sol constructed the two-spare example with unit marks and redistribution of the two released units. The proof here uses both sides of a reference partition, all fixed widths above one, and arbitrary redistribution of the entire marking.

## The theorem

Fix an integer $h\ge2$ and $0<\eta<1$. For every sufficiently large $k$, let $n=2k+h$. For **every** integral marking
$$
               1\le e_i\le (1-\eta)k/2,\qquad W=e(N),
$$
there is a coloring with exactly $1+e(S)$ names on each $k$-set $S$ and $W+h+2$ names in total, disjoint lists on disjoint sets, with the following property.

* Delete **any** two points $x,y$. Write $M=N\setminus\{x,y\}$.
* Choose **any** nonnegative integral marking $e'$ on $M$ of total $W$.
* Give each $(k-1)$-set $A$ of $M$ at least $1+e'(A)$ names from the original palette.

Even without checking conflicts among the new rows, at least $\exp(c_\eta k)$ old memberships on $k$-sets in $M$ must be erased to avoid conflicts with them. If the original marks are bounded by a fixed $b$, the bound improves to
$$
                         c_{b,h}\,4^k/k^{5h}.                       \tag{1}
$$
All constants are positive. The construction works simultaneously for every pair and allocation. Enlarging the original classes cannot weaken the bound.

The palette is at the **conjectured** price. With unit marks this gives $(k+1)$-fold colorings on $2k+2h+2$ names. A saving would have one fewer name. The theorem rules out an unrestricted contraction rule at the conjectured price and leaves the saving hypothesis available for induction.

## Where the shortage will occur

Set $m=k+1$. We will choose many $m$-sets $U$, writing $V_U=N\setminus U$. The union of the palettes on the $k$-sets in $V_U$ will contain all $h+2$ auxiliary names and all $e_i$ names belonging to each $i\in V_U$. Suppose $x,y\in U$ and set $A=U\setminus\{x,y\}$. For the [exact compatibility lists](Bare-Contraction.md#what-can-be-kept-in-a-contraction) this gives
$$
                   |L(A)|\le e(U).
$$
Thus a single row fails whenever
$$
                            e'(A)\ge e(U).                         \tag{2}
$$
The $V_U$ for distinct choices will have no common $k$-set. Each failing row therefore costs a separate erasure, by [the union formula](Bare-Contraction.md#what-can-be-kept-in-a-contraction). This tests compatibility with all bare sites even when the new names need not come from the two lifts.

## Separated choices for all allocations

Partition $N=R\sqcup B\sqcup P$ with $|P|=h$, $|R|,|B|$ odd, $|R|+|B|=2k$, taking $|R|=k$ for odd $k$ and $k+1$ for even $k$. Let $D=6h+10$. Use only candidates satisfying
$$
                  \left||U\cap R|-k/2\right|\ge D.                \tag{3}
$$
Require distinct choices $U,U'$ to have
$$
               |U\cap U'|\ge 2h+1,\qquad |U\setminus U'|\ge 2h.  \tag{4}
$$
We show that a single family satisfying these conditions gives the asserted number of failures (2) for each pair and allocation.

### Finding candidates before separation

Fix the pair and allocation. Put $w=e_x+e_y$, $b_i'=e'_i-e_i$ on $M$, so $\sum_M b_i'=w$. Select a subset $T_0$ of at most $w$ points with positive differences whose sum $a$ is at least $w$. This uses integrality. Put $T=T_0\cup\{x,y\}$. For uniform $U$ containing $T$, before imposing (3), the expected sum of differences on $A$ is
$$
            a+\frac{m-|T|}{n-|T|}(w-a)\ \ge\ w .
$$
We can keep this inequality in a layer satisfying (3). Indeed for fixed $l=|U\cap R|$ the conditional expectation is affine in $l$, by symmetry within $R\setminus T$ and $N\setminus(R\cup T)$. Choose an integer on the favorable side of the mean of $l$, within $2D+3$ of it, satisfying (3). This is feasible for all large $k$. Each of the two parts outside $T$ has size at least $\eta k-O(1)$, and the fraction $(m-|T|)/(n-|T|)$ stays bounded away from zero and one in terms of $\eta$. Thus the mean is linearly far from both ends of the feasible range.

The number of candidates in this layer is
$$
        \binom{|R\setminus T|}{l-|R\cap T|}
        \binom{|N\setminus(R\cup T)|}{m-l-|T\setminus R|}.
$$
Each binomial has both lower parts of linear size. Thus the product is exponential in $k$, with rate bounded below in terms of $\eta$ alone. For bounded marks, $|T|\le2b+2$, each choice is within bounded distance of half, and the product is at least $c\,4^k/k$ by the central binomial estimate. On this layer an integer random variable of mean at least $w$ and maximum at most $W$, here $b'(A)$, has probability at least $1/(W+1)$ of being at least $w$. This follows by bounding every value below $w$ by $w-1$. Since $W=O_h(k^2)$, the number $F$ of candidates satisfying (2) and (3) for our test is still exponential. For bounded marks it is at least $c\,4^k/k^2$.

### Thinning once for all tests

Make candidates (3) adjacent if they violate (4). The maximum degree $\Delta$ satisfies
$$
 \Delta\le
 \sum_{j=0}^{2h-1}\binom mj\binom{n-m}j+
 \sum_{j=0}^{2h}\binom mj\binom{n-m}{m-j}=O_h(k^{5h-2}).
$$
Here $n-m=m+h-2$. Choose candidates independently with probability $1/(2(\Delta+1))$ and keep only those chosen with no chosen neighbor. Each survives with probability at least $p=1/(4(\Delta+1))$, by a union bound conditional on being chosen.

Partition the candidate vertices into at most $q=(\Delta+1)^2$ classes by greedily coloring the square of this graph. In a class the survival events are independent because the closed neighborhoods are disjoint. For the test above, discard from the **count** all classes containing fewer than $F/(2q)$ of its candidates. At least $F/2$ candidates remain. In a remaining class with $f$ candidates the probability of fewer than $pf/2$ survivors is at most $\exp(-pf/8)$ by the independent Bernoulli lower-tail bound. Thus with failure probability at most $q\exp(-pF/(16q))$ the test has at least $pF/4$ survivors. There are only $\exp(O_h(k\log k))$ tests, even including every permitted $e$, since each entry of $e'$ is at most $W$. The union bound gives a simultaneous choice. For bounded marks use the stronger value of $F$ above to obtain (1).

## Making all shortages at once

For now give every point one mark. The palette consists of the point names, two majority colors $u,v$, and $h$ more colors indexed by $P$. Fix two distinct colors $c,d$ in the last group. We build an exact $(k+1)$-fold coloring.

### Point names

Start each site with its own $k$ point names. Make two changes.

* If $S\cap U=\{i\}$ for a chosen $U$, remove $i$ from $S$'s list. Call all such $S$ the family $\mathcal X$.
* For each $i\in U$, add name $i$ to the facet $U-i$.

Each site in $\mathcal X$ loses exactly one name. Indeed (4) gives
$$
 |V_U\cap V_{U'}|=n-m-|U\setminus U'|\le k-h-1,
$$
so a site meeting two different choices in singletons would have at most $k-h+1<k$ points. No facet of a chosen $U$ suffers a deletion or gets two additions, by (4). Each point class is intersecting. An ordinary occurrence of $i$ disjoint from $U-i$ was removed, and two added facets meet by (4).

### A single auxiliary color away from the changes

Use $u$ for strict majority in $R$ and $v$ for strict majority in $B$. Both cannot hold because the two majority thresholds sum to $k+1$. All remaining sites meet $P$ and take the color of their first point there, in a fixed order. This is proper by intersections within a majority block or at the specified point. A site using a color indexed by $P$ at this stage has at least $(|R|+1)/2-h$ points of $R$ and at least $(|B|+1)/2-h$ of $B$.

We will use that a $k$-site having at least $k/2+2h+1$ points in one of $R,B$ meets every such original $P$-colored site. Call the block with this many points its majority block. Every site missing at most $h$ points of a chosen $U$ has this property, with majority block $R$ for large $|U\cap R|$ in (3), and $B$ for small. Every site missing at most $h$ points of $V_U$ has the opposite majority block. To check these bounds, its $R$-count differs from $|U\cap R|$ or $|R|-|U\cap R|$, respectively, by at most $h$. At most $h$ points are outside the two blocks. The choice of $D$ gives the claimed margins.

### Moving the auxiliary colors

Omit the auxiliary color at each facet of a chosen $U$. Give each $S\in\mathcal X$ the extra name $c$ in addition to its majority color. It misses only $h$ points of the corresponding $V_U$.

For each $U$ let $a_U$ be the majority color on the $U$ side and $b_U$ the other majority color. All sites in $V_U$ currently have $b_U$. They are outside $\mathcal X$ by the intersection bound on distinct $V_U$, and cannot be facets of any chosen middle set by (4). Select distinct $k$-sets in $V_U$, one $T_U^j$ for each auxiliary name $j\ne b_U$. Replace $b_U$ by $j$ there, leaving some site unchanged. Impose just one constraint,
$$
                  V_U\setminus T_U^{a_U}\ \subseteq\ T_U^d .       \tag{5}
$$
There are $h-1\ge1$ points to include and arbitrarily many choices for large $k$, since $h$ is fixed. Sets chosen for different $U$ are distinct by (4).

Finally, wherever an original $a_U$ site disjoint from $T_U^{a_U}$ still needs its single auxiliary color, move it to $d$. Such a site lies in $U\cup(V_U\setminus T_U^{a_U})$. It misses at most $h$ points of $U$ and contains a point of $V_U\setminus T_U^{a_U}$, since the facets were already cleared. It cannot be in $\mathcal X$ or in any $V_{U'}$ because it meets every $U'$ in at least $h+1$ points. It cannot require this move for two different choices. Indeed the intersection of their two containing sets has size at most
$$
                   |U\cap U'|+2(h-1)\le k-1.                     \tag{6}
$$

### Checking all intersections

* Each majority color remains proper on its old sites. Its new occurrences meet one another, because $|V_U\cap V_{U'}|\ge 2h+1$ for distinct choices by (4) and $n-2m=h-2$. Each such occurrence misses at most $h$ points of its $V_U$. All disjoint old occurrences were removed.
* All new occurrences of colors indexed by $P$ meet the old sites of these colors by the majority estimates. Those on the $V_U$ sides, including $\mathcal X$, meet one another by the same $V_U$ intersection bound, or within one $V_U$ by size. The sites moved to $d$ on the $U$ sides meet each other by (4), since each misses at most $h$ points of its $U$. They meet $T_U^d$ by (5) and $T_{U'}^d$ by (6), using $V_{U'}\setminus T_{U'}^d$ for the second added set there. No site in $\mathcal X$ needs $d$.

Thus a facet of $U$ has $k+1$ point names, a site in $\mathcal X$ has $k-1$ point names and two auxiliary names, and every other site has $k$ point names and one auxiliary name. Every $V_U$ sees all auxiliary names and all its point names. For general $e$ add $e_i-1$ fresh point stars at $i$. This produces the specified lists and the union required for (2). Together with the separated choices this proves the theorem.

### Empty cores for the unit marking

For unit marks **all** the original classes have empty total intersection. Each point $i$ belongs to some $U$ by taking a pair through it, so its name occurs away from $i$. It still occurs through $i$ avoiding any other given point on sites with $R$-count within two of $k/2$. These sites exist by choosing the two block sizes first and then including or avoiding the specified points. They are unaffected by the changes above. The same argument with exactly a bare majority of one block gives empty total intersection for each majority color. For a color indexed by $p\in P$ use sites selecting just $p$ in $P$ and the lower half of each odd block. Their intersection is $\{p\}$. For $U$ containing $p$ the assigned site $T_U^p$ avoids it.

## Why the changes alone cannot give a saving

In a saving, assign $e_i$ distinct names to each point $i$ disjointly in any manner. Call the $h+1$ remaining names free. For **every** cyclic order, some site $S$ stable in this order uses no free name. Otherwise a choice of one free name at each stable site would contradict [Schrijver's stable Kneser theorem](https://ir.cwi.nl/pub/9898/9898D.pdf#page=1). Consequently $S$ uses a name assigned outside $S$.

This also locates such a displacement simultaneously for many blocks. For each cyclic interval $I$ we have
$$
             k-\left\lceil (n-|I|)/2\right\rceil\le |I\cap S|
                         \le \lceil |I|/2\rceil .
$$
Indeed $S$ is stable on both arcs. In particular order $R,B,P$ consecutively. Every site changed in the construction has $R$-count outside this interval of possible counts for $I=R$. Even changing the names on **all** those extreme sites arbitrarily while keeping the point names undisplaced on the other sites cannot reach the saved price.

## What a rank induction must use

Even the [enlarged lists](Bare-Contraction.md#what-can-be-kept-in-a-contraction) can fail at individual rows for every pair, with the failures unaffected by reallocating the entire marking. A proof by contraction must use a feature of the saved palette, impose additional structure on a minimal failure, or allow changes of many bare sites. These examples localize their changes near separated middle sets. The untouched sites still use an ordinary $(h+2)$-coloring on top of the point names. Reducing this part to $h+1$ colors is a separate requirement.

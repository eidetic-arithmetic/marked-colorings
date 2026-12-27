# Short exception lists and transversal triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two size tests

Take a maximal intersecting family of five-sets on $n$ points. An exception at $x$ is a member missing $x$. The following tests use no covering or minimality hypothesis on any other family.

1. Suppose **no pair meets every member**. One of these alternatives holds at the indicated orders.
   * Some point has three exceptions.
   * Some point has exactly four exceptions and the size of the family is at most $B$.
   * At some point the exceptions are a five-set $J$ and three to five sets $Q+v$ with $|Q|=4$, $Q$ disjoint from $J$ and $v\in J$. The size is at most $C$.
   * The size is at most $A$.

| $n$ | $A$ | $B$ | $C$ |
|---|---:|---:|---:|
| 23 | 2660 | 2440 | 2611 |
| 24 | 2841 | 2744 | 2942 |
| 25 | 3039 | 3066 | 3293 |
| 26 | 3320 | 3406 | 3664 |
| 27 | 3664 | 3764 | 4055 |
| 28 | 4025 | 4140 | 4466 |
| 29 | 4403 | 4534 | 4897 |
| 30 | 4798 | 4946 | 5348 |
| 31 | 5210 | 5376 | 5819 |
| 32 | 5639 | 5824 | 6310 |

2. Suppose **just one pair meets every member**, and each endpoint has at least four exceptions. For every $n\ge18$ set $N=n-2$. In addition to the $\binom N3$ members through the pair there are at most
$$
        \binom N4-\binom{N-3}4-\binom{N-4}4+\binom{N-7}4+N-2.
$$
This gives 2198 additional members at 26. The bound on the two links of four-sets is sharp.

Run [upper_triples.py](upper_triples.py) and [upper_four.py](upper_four.py) respectively. The first also implements formulas for all $n\ge23$ in its functions $\mathrm{bounds}(n)$ and $\mathrm{sample}(n)$. Use the maximum of the first tuple for $A$ and entries 18 and 20 of the second plus four and six for $B,C$. The first test distinguishes the two short lists from the remaining cases even when the ordinary size bound [from Frankl–Wang](five.md#normalization-and-capacities) is attained.

## Counting covers of triples

Use $V(m,k,p,D)$ and $H(m,k,p)$ from the [two counting rules](pair-approximation.md#two-counting-rules), implemented by **covers** and **hit**. Here $H$ uses rank at most four. A cover is a set hitting every edge.

Let $W(m,k,p,D)$ bound the number of $k$-covers of $p$ triples on $m$ points with maximum degree at most $D$ and pair degrees at most four. Take zero if $k<0$ or $kD<p$, and $\binom mk$ if $p=0$ and $k\ge0$. Otherwise use the smaller of $\binom mk$ and
$$
 \max_{\lceil p/k\rceil\le d\le\min(D,p)}
 \min\{3w,\ w+V(m-1,k,d,4)\},\qquad
 w=W(m-1,k-1,p-d,d).
$$
Indeed if $d$ is the maximum degree, any selected point leaves at least $p-d$ triples to cover. Branch on one of the three points of a fixed triple. Alternatively include a point of degree $d$, or omit it and cover all $d$ edges of its link graph.

For a family $\mathcal H$ of nonempty sets of rank at most four with no transversal pair, let $p$ count its transversal triples. Then $p\le64$, each point lies in at most 16, and each pair in at most four. Starting from any fixed set of at most two points, at each step choose one point from a member not yet hit. The number of four-sets meeting all of $\mathcal H$ is at most
$$
             J(m,p)=\min(H(m,4,0),\ 256+(m-7)p).
$$
Use the [ordered branching count](thirtyseven.md#the-remaining-class-bounds). Order the member used at each step and branch on the first point taken there. At most $4^3$ branches have a fourth choice, each of at most four points unless the triple is transversal. Each transversal triple can follow at most one branch as a set, with at most $m-3$ fourth choices there.

## No transversal pair

Write $\tau$ for the least size of a transversal of the given family $\mathcal F$. We have $3\le\tau\le5$. We first dispose of all cases except the one in which the transversal triples share a point.

### Transversal size five

A fixed set of $j$ points belongs to at most $5^{5-j}$ members by branching on missed members. In particular $M=|\mathcal F|\le3125$. Write $d_S$ for the degree of $S$ in the family. Every pair of members, including equal ones, intersects in $i\ge1$ points. Sum $i\ge1+\binom i2-\binom i3$ over ordered pairs, use Cauchy–Schwarz on the pair degrees and $d_S\le25$ on triples. This gives
$$
 3125M\ \ge\ \sum_{|S|=1}d_S^2
 \ \ge\ M^2+\frac{100M^2}{\binom n2}-250M .
$$

### Transversal size four

Fix a transversal $U$ of size four and put $m=n-4$. A trace is the exact intersection with $U$. At $i\in U$ write $\mathcal H_i$ for the outside parts of members missing $i$. This is a family of rank at most four with no transversal pair. Each outside four-set at singleton trace $i$ meets it.

In the family of transversal triples of $\mathcal H_i$, the maximum degree is at most **13**. Indeed if $s$ has degree at least 14, take 14 edges of the link at $s$. The graph has maximum degree at most four. Every outside part of a member missing $i,s$ covers this graph. These parts must have size four and $V(m-1,4,14,4)=2$. In the cover recurrence the states $(k,p)=(4,14),(3,10)$ force $d=4$, and $V(\cdot,2,6,4)=1$. Thus this estimate is independent of $m$ in our range. They have empty intersection, since $\tau=4$, so exactly two disjoint four-sets occur. Both must be accompanied by the same singleton of $U$ for the original members to meet. This puts a third point in all members missing $i,s$, again impossible.

Take the largest triple count $p$ over the four choices of $i$. The four singleton traces together contribute at most
$$
 J(m,p)+3\min\{J(m,p), W(m,4,p,13)\}.
$$
Indeed every other singleton trace covers those $p$ triples. Use the [complementary pair estimate](pair-approximation.md#minimum-transversal-size-at-least-four) on each of the three opposite pairs of traces. With $a=\binom{m-1}2-\binom{m-5}2$ it gives
$$
 \max\left\{H(m,3,16)+1,\ 2\max_{0\le j\le2}(ja+(3-j)^2(m-2))\right\}.
$$
Add $4m+1$ for all larger traces.

### Transversal triples without a common point

By maximality all extensions of every transversal triple are members. Use the [three patterns](pair-approximation.md#triple-transversals-without-a-common-point) and the [trace estimate with the link sizes retained](thirtyseven.md#the-remaining-class-bounds), with no pair purchases. In the function **triples** take price $\binom n5$ so a purchase cannot give a strict improvement over the direct bound. For clarity, on $h$ outside points the bound with a disjoint supported pair of link size one, two through $3(h-2)$, or larger is respectively
$$
 \binom h3-\binom{h-3}3,\qquad
 \binom h3-\binom{h-2}3+h-2,\qquad
 \max\left\{\binom{h-1}2+4(h-2),9(h-2)\right\}.
$$
These follow by hitting one triple, two distinct triples, or two triples meeting in at most one point. The other trace estimates count extensions or use the regular bipartite disjointness graph on pairs. Hence the argument works throughout the stated range.

## A common point of the transversal triples

Call the point $x$ and its exception family $\mathcal E$. Since $\mathcal E$ is intersecting with empty core, it has at least three members. We can assume at least four. Let $G$ be the graph of its transversal pairs and $r$ its number of edges. We have $r\ge1$, maximum degree at most five, and every exception is a vertex cover of $G$.

### A small sample of exceptions

Choose a minimal subfamily of $\mathcal E$ with empty core and pad to four members if necessary. A minimal sample has at most six members, since each misses a distinct point common to all others. Let $b$ and $v$ count its transversal pairs and its transversal four-sets on the $n-1$ points off $x$.

For four members enumerate the sizes of the fourteen nonempty proper membership regions. Use row sums five and pair intersections from one through four. This is **witnesses** in the checker. For each choice compute $b,v$ by inclusion-exclusion over the 16 unions.

With five members there are five designated points and each row consists of four of them and one extra point. At least two different extras occur. Pairs meeting all rows number fifteen, plus one if there are exactly two extras. Indeed take two designated points or one together with the extra in its missing row, or take all extra points. For four-sets take all containing at least two designated points, at most $5\binom{n-7}2$ more containing one, and at most $\binom{n-8}2$ or $n-9$ containing none according as two extras occur or more. With six rows count all sets containing at least two of six designated points.

The only $b\ge18$ are 18 and 20, both in four-row samples. If $r\ge18$ we obtain a short list as follows.

* For $b=18$ the checker enumerates all covers of the pair graph of size four and five on the union. There are zero and four respectively. Since $r=b$, every exception must be one of the four selected. The size is at most $v+4$.
* For $b=20$ three of the rows share a four-set $Q$. The fourth $J$ is disjoint from $Q$ and contains the three different tails. The pair graph is $K_{4,5}$ between $Q$ and $J$. A five-set covering all but at most two of its edges must contain one side. Indeed if the numbers missing on the two sides are both positive, their sum is at least four and their product at least three. Every exception thus equals $J$ or contains $Q$ together with a point of $J$. The size is at most $v+6$.

### Missing pairs

For $r\le17$ let $v_b$ be the largest bound on $v$ computed for each $b$. The number of members through $x$ is at most
$$
 \max_{b\ge r}\left[v_b-
 \max_{0\le l\le b-r}\left\{
 l\binom{n-8}2-\binom l2-(n-10)\min(4l,\binom l2)
 \right\}\right].                                                   \tag{1}
$$
For each of $l$ sample pairs missing in $G$, choose an exception avoiding that pair. Every extension of the pair to a four-set off $x$ avoiding the chosen exception is counted in $v$, but cannot be used at $x$. This excludes $\binom{n-8}2$ choices. The lists of two disjoint pairs meet in at most one four-set. For adjacent pairs the lists meet in at most $n-9$ four-sets. There are at most $4l$ adjacent pairs of edges in the selected list by the degree bound five on the sample pair graph. This proves (1).

### Traces and the same exceptions

Choose a maximum-degree vertex $i$ of $G$ and a highest-degree neighbor $j$. Write $d,e$ for their degrees, $m=n-3$ and $p=r-d-e+1$. The edges avoiding both vertices satisfy
$$
                 p\le(d-1)(e-1)+(5-d)d .
$$
Indeed an exception missing $i$ comprises its neighbors and $5-d$ other points. Each neighbor other than $j$ accounts for at most $e-1$ of these edges. Each further point accounts for at most $d$.

Use the [common point calculation](pair-approximation.md#triple-transversals-through-a-common-point) at the transversal $\{x,i,j\}$. Write $A_v$ for outside four-sets at trace $v$, $B_v$ for outside triples at the complementary trace and $\mathcal H_v$ for outside parts of members missing $v$. The common intersections in $A_x,A_i,A_j$ have sizes $0,e-1,d-1$. With $D=\min(d,4)$ we have
$$
 |A_x|\le H(m,4,p),\quad |A_i|,|A_j|\le V(m,4,p,D),\quad
 |B_x|\le V(m,3,p,D).
$$
For common intersection size $c$ in $A_v$ bound $|B_v|$ by
$$
              \binom m3-\binom{m-c}3+(4-c)^2(m-5).
$$
For $A_i,A_j$ additionally use, for $c=1,2,3,4$ respectively,
$$
 H(m-1,3,16),\quad \binom{m-2}2-\binom{m-6}2,\quad m-3,\quad 1.
$$

If $e=1$, $\mathcal H_i$ has no transversal pair because every transversal triple contains $x$. Let $a$ count its transversal triples. Use $|A_i|\le J(m,a)$, $|A_x|,|A_j|\le W(m,4,a,16)$ and $|B_i|\le W(m,3,a,16)$. When $d=1$ choose the order of $i,j$ so $a$ is larger or tied, which gives $|A_j|\le J(m,a)$ too. If also $p=0$, the only transversal triple is $\{x,i,j\}$. The three points are interchangeable, so choose $i$ maximizing $a$ among all three and bound $|A_x|$ by $J(m,a)$ as well. In this last case the choice of common point $x$ can be made first in this way. If it has only three exceptions use the first alternative in the theorem.

Use (1) and $\binom m2+|A_x|+|B_i|+|B_j|$ for the through-center bound. Use $V(n-1,5,r,5)$ and $|A_i|+|A_j|+|B_x|$ for the exceptions. Take the smaller bound in each comparison and add.

### Two disjoint four-leaf stars

One case also uses a shadow estimate. If $(d,e,p)=(4,1,4)$, the four neighbors of $i$ are leaves. The other point $s$ of an exception missing $i$ must cover all four remaining edges. Thus $G$ consists of two disjoint four-leaf stars and isolated vertices. Every exception missing $i$ equals the four neighbors of $i$ together with $s$, and conversely with $i,s$ exchanged. Indeed an exception missing both centers would need all eight leaves.

Write $L=\sum_{h=0}^2\binom{m-1-h}{m-3-h}$. Either there are at most $L+1$ exceptions or at least $L$ distinct triples on $m$ points accompany both centers. In the second case the complements of these triples have four-shadow of size at least
$$
                   \binom{m-1}4+\binom{m-2}3+\binom{m-3}2
$$
by Kruskal–Katona. Thus at most $m-3$ four-sets avoiding $i,s$ can be used through $x$. Those using at least one of $i,s$ number at most
$$
              2\left(\binom{m+1}3-\binom{m-4}3\right)-\binom m2.
$$
For each center require meeting its unique avoiding exception. The choices using both centers are counted twice. This completes the calculation for $A$.

## Four members on each side

Let $\mathcal U,\mathcal V$ be cross-intersecting families of four-sets on $N\ge16$ points. Assume each family has empty intersection and at least four members. We prove
$$
 |\mathcal U|+|\mathcal V|\le
 H=\binom N4-\binom{N-3}4-\binom{N-4}4+\binom{N-7}4+N-2.
$$
For equality take a triple and a disjoint four-set. Use the four-set and three extensions of the triple by distinct points of the four-set on one side. Use all covers of this list on the other side. Besides meeting both prescribed sets a cover can avoid the triple and use the three extension points with any other point off the triple.

Follow the [blocked shift](cross-four.md#a-blocked-shift). Shifting both families while preserving empty intersection retains their sizes. In the fully shifted case [Frankl's bound](cross-four.md#a-blocked-shift) of $10\binom{N-5}2+10(N-5)+10$ suffices. Otherwise take a blocked pair $ij$ for $\mathcal U$, put $m=N-2$, and use the following lists on the $m$ outside points.

* The four-sets in $\mathcal U$ all meet $ij$. Those using just $i$, just $j$ give nonempty disjoint lists of triples $X,Y$ respectively. Those using both give a pair list $P$.
* The corresponding triple lists in $\mathcal V$ are $X',Y'$. Write $Z$ for the four-sets using neither point. At most $\binom m2$ use both points.

Write $B=\binom m3-\binom{m-3}3+1$, $d=\binom{m-4}2-1$, and $h=6\binom{m-4}2+4(m-4)+5$. Each of $X,Y'$ and $Y,X'$ is a cross-intersecting pair of triple families. Whenever both lists are nonempty, their sizes sum to at most $B$, or $B-d$ if both have at least two members, by the [two triple bounds](cross-four.md#two-small-bounds).

If $Z$ is empty, both primed triple lists are nonempty, giving total at most $2\binom m2+2B$. For $Z$ nonempty with a common point use the [same bound as before](cross-four.md#a-blocked-shift) of
$$
     \binom m2+2B+d+\binom m2-\binom{m-4}2+
        \binom{m-1}3-\binom{m-4}3 .
$$

Suppose now $Z$ has empty intersection. The lists $X,Y,P$ together also have empty intersection. The following all give $|P|+|Z|\le h-4$.

* For $P$ empty use $|Z|+|X|+|Y|\le h$ by [the four-triple bound](cross-mixed.md#theorem). The disjointness of $X,Y$ and $|\mathcal U|\ge4$ matter here.
* For $P$ a singleton select three distinct triples in $X\cup Y$ such that together with this pair they have empty intersection. Use one triple avoiding each endpoint and pad to three. The checker enumerates all lists of three distinct triples up to relabeling by [adding a row at a time](cross-mixed.md#replay), then every placement of the pair. Add one to the count of four-sets meeting the four chosen rows by inclusion-exclusion. Each resulting bound $D$ satisfies $D\le h-4$ and $D+2B-d+\binom m2\le H$.
* For at least two pairs use the [two-pair estimate](cross-four.md#when-the-four-sets-off-the-pair-have-no-common-point)
$$
              |P|+|Z|\le \binom{m-1}3-\binom{m-4}3+\binom{m-3}2+16.
$$

If both primed lists are empty then $|X|+|Y|\le B+d$ by one member of $Z$. If just $Y'$ is empty, $|Y|+|X'|\le B$. Either $|X|\le\binom{m-1}2$, or $X$ has empty intersection and at least four members, giving $|X|+|Z|\le h$ by the same four-triple bound. In the latter case use $|P|\le16$. Exchange $i,j$ for the other case.

It remains to take both primed lists nonempty. With two or more pairs in $P$ the two-pair estimate plus $\binom m2+2B$ suffices. A singleton $P$ forces one of $X,Y$ to have at least two members. If its opposite primed list has size at least two, apply the stronger sum bound $B-d$ to this parenthesis and $B$ to the other. If that primed list is a singleton, the following observation works also with $P$ empty. For an unprimed list with a common point, or with at most three members, the sum with its singleton opposite is at most $\binom{m-1}2+1\le B-d$. Otherwise combine that list with $Z$ for the bound $h$, and add $|P|+1+B+\binom m2$. This handles the singleton pair case.

With $P$ empty and $|X|,|Y|\ge2$ use the same observation when a primed list is a singleton, combining with $Z$ if needed. If both primed lists have size at least two use $\binom m2+2(B-d)+h-4$. Finally suppose $P$ empty, $|Y|=1$ and $|X|\ge3$, interchanging $i,j$ if necessary. Then $|X'|\le B-1$ and
$$
                    |Y'|\le \binom m3-\binom{m-2}3+1.
$$
Indeed replace three members of $X$ by the first three triples in lexicographic order using [the shadow comparison](cross-four.md#two-small-bounds). A transversal triple meets their shared pair or equals their three remaining points. Thus
$$
 |\mathcal U|+|\mathcal V|
 \le\binom m2+h+(B-1)+\binom m3-\binom{m-2}3+1=H .
$$

All numerical comparisons hold by nonnegative forward differences through order four starting at $m=14$. See [upper_four.py](upper_four.py). In the application to a five-family with exactly one transversal pair, take the two links using exactly one endpoint. They are cross-intersecting and have empty intersection by uniqueness of the pair. This proves the second test. The extremal links above give equality for a maximal five-family as well. Each has empty intersection, so neither link can grow by the proved bound. Include all sets through the pair. Any set missing both endpoints is disjoint from some extension of the pair. No second pair can be transversal, by the empty intersections and the full first pair.

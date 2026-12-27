# A single transversal pair with two long lists

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $\mathcal U,\mathcal V$ be cross-intersecting families of four-sets on $N=n-2$ points, $n\ge18$. Each has empty intersection and at least five members. In each family suppose that no triple belongs to all but at most one member. The upper bound $H(n)$ on their size sum given below has the following values.

| $n$ | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $H(n)$ | 697 | 820 | 953 | 1096 | 1249 | 1412 | 1585 | 1768 | **1961** | 2164 | 2381 |

In a maximal intersecting five-family with **exactly one transversal pair**, the two links using exactly one endpoint have empty intersection by uniqueness and are cross-intersecting. If the family admits neither of the [two short-list assignments](Opposite-Eight.md#theorem), both links have the extra properties above. Thus the total size is at most $\binom N3+H(n)$. For shorter lists with both links of size at least four the [earlier bound](Upper-Triples.md#four-members-on-each-side) still applies.

Run `python3 -B upper_hard.py`. The [checker](upper_hard.py) takes the maximum of the following small and large cases. Put $m=N-2$ and $L=2m+18$.

## A family of size at most L

Suppose $|\mathcal U|\le L$. Let $G$ be the graph of its transversal pairs, with $r$ edges and maximum degree at most four by empty intersection. Every member of $\mathcal U$ is a four-cover of $G$, hence use the [graph-cover bound](pair-approximation.md) $|\mathcal U|\le\operatorname{covers}(N,4,r,4)$ as well.

Choose a minimal sample of members of $\mathcal U$ with empty intersection. Pad to four members if necessary. The only larger minimal sample has five rows, each missing a distinct point in all the other rows. This forces all four-subsets of five points. There are ten pair transversals and $\sum_{i=2}^4\binom5i\binom{N-5}{4-i}$ transversal four-sets.

For a four-row sample use the fourteen nonempty proper membership regions. Enumerate all region sizes with each row sum four and each pair of rows meeting in fewer than four points. Zero intersections between rows are allowed. Compute the number $p$ of transversal pairs and the number $v$ of transversal fours by the pair test and inclusion-exclusion respectively.

* The maximum $p$ is twelve. At $p=12$ three rows have a common triple and the fourth row is disjoint from that triple. The pair graph consists of all pairs across these two sets. A four-set missing both a point of the triple and one of the opposite four points misses at least two edges, since it omits at least three of the seven points. Thus $r\ge11$ implies that every member of $\mathcal U$ contains the triple or equals the opposite four-set, contrary to hypothesis.
* At $p=11$ the checker counts the covers of the sample pair graph on the union of the rows. It has zero covers of size three and four of size four. Thus $r=11$ would force $|\mathcal U|\le4$.

Consequently $r\le10$. Every member of $\mathcal V$ is among the $v$ transversal four-sets of the sample. Use the [missing-pair count](Upper-Triples.md#missing-pairs) to obtain
$$
 |\mathcal V|\le
 v-\max_{0\le j\le p-r}
 \left[j\binom{N-6}2-\binom j2-(N-8)\min\{3j,\binom j2\}\right].
$$
Indeed each of $j$ missing sample pairs has a disjoint row of $\mathcal U$. Its extensions avoiding that row are forbidden. Two lists of such extensions meet in at most one four-set for disjoint pairs, at most $N-7$ for adjacent pairs. Among the $j$ pairs at most $3j$ pairs of edges are adjacent by the sample degree bound. Maximize over the possible samples for each $r$ before adding the bound on $|\mathcal U|$.

## Two larger families

Use the [blocked shift](cross-four.md#a-blocked-shift) preserving sizes and empty intersections. We no longer require that the property about triples survive the shifts. In the fully shifted case the quoted theorem of Frankl gives $10\binom{N-5}2+10(N-5)+10$.

Otherwise use the notation of the [four-member proof](Upper-Triples.md#four-members-on-each-side). The blocked pair $ij$ meets every member of $\mathcal U$. It gives nonempty disjoint lists of triples $X,Y$ for the rows using just $i$, just $j$, and a pair list $P$ for those using both. Use $X',Y'$ from $\mathcal V$ analogously and let $Z$ be its four-sets avoiding $ij$. Write
$$
 A=\binom m2,\quad B=\binom m3-\binom{m-3}3+1,\quad
 d=\binom{m-4}2-1,\quad h=6\binom{m-4}2+4(m-4)+5,
$$
$$
 U=\binom{m-1}3-\binom{m-4}3,\qquad
 D=\binom{m-1}2-\binom{m-5}2.
$$
Bound the total by
$$
 A+(|X|+|Y'|)+(|Y|+|X'|)+|P|+|Z|.
$$
When both lists in a parenthesis are nonempty use $B$, or $B-d$ when both have size at least two, by the [triple bounds](cross-four.md#two-small-bounds). If $Z$ is empty use $2A+2B$.

Suppose $Z$ has a common point $v$. As before $|P|\le A-\binom{m-4}2$ and $|Z|\le U$. For $|Z|=1$ use those pair-list and singleton bounds with $2B+d$ for the two parentheses together. For $|Z|\ge2$ improve $|P|+|Z|$ to
$$
 \max\left(m-1+U,\ A-\binom{m-4}2+\binom{m-1}3-\binom{m-3}3\right).
$$
Either every pair of $P$ contains $v$ or the triples accompanying $v$ must meet a specified pair. The two parentheses together cost at most $2B$ for both primed lists nonempty and at most $B+d$ when both are empty by disjointness of $X,Y$. For just one empty primed list use
$$
 B+\binom m3-2\binom{m-4}3+\binom{m-5}3
$$
by hitting two distinct members of $Z$ on the unpaired side.

It remains to consider $Z$ nonempty with empty intersection. Use $|P|\le16$, $|P|+|Z|\le h-4$ from the four-member proof. If both primed lists are empty use $B+d$ for the two parentheses. If just $Y'$ is empty use $B$ for the second, with either $|X|\le\max(3,D)$ or $|X|+|Z|\le h$. Indeed triples through one point must meet a member of $Z$ missing that point, giving at most $D$. Otherwise use the [four-triple bound](cross-mixed.md#theorem) when $|X|\ge4$. Exchange the indices for the other empty primed list.

Finally take both primed lists nonempty and $|X|\ge|Y|$. Thus $|X|\ge m+2$ by $|\mathcal U|>L$. Use $B$ for the second parenthesis.

* When $|P|\ge2$ use $|P|+|Z|\le U+\binom{m-3}2+16$ from the [two-pair count](cross-four.md#when-the-four-sets-off-the-pair-have-no-common-point).
* The same bound holds when $X$ has a common point $v$. At least one row of $P,Y$ misses $v$, so at most $U$ members of $Z$ use $v$. Those avoiding $v$ must cover at least $m+2$ pairs on $m-1$ points. By Kruskal–Katona the most four-covers arise for the first pairs in lexicographic order. The first $m-2$ force the first point and the next four force the second, leaving at most $\binom{m-3}2$ choices.
* In either of these cases use $B-d$ for the first parenthesis if $|Y'|\ge2$ or if $X$ has a common point, as $D+1\le B-d$. Otherwise use $|X|+|Z|\le h$ and add at most $16+1$ for $P,Y'$.
* In the remaining case $|P|\le1$ and $X$ has empty intersection. Again $|X|+|Z|\le h$. A transversal triple of $X$ can be counted by choosing its first contact with one row, then its first contact with a row avoiding the chosen point, skipping any already excluded points. This gives the [ordered bound](pair-approximation.md)
$$
 |Y'|\le\sum_{i,j=0}^2(m-2-i-j).
$$
If the second row overlaps the skipped points, omit those choices and order its remaining points from zero. This proves the last bound used in the calculation.

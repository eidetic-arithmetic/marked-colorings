# The distance to a cheaper marked cover

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A finite theorem for all ranks

Fix $k\ge2$, $0\le r<k$, put $d=k-r$ and give each $k$-set demand $d+e(S)$ for nonnegative integral point weights. This includes every fold $kq-r$ by adding $q-1$ to every point. Write $R(n,e)$ for the minimum number of individual incidences one must delete to cover the remaining demand with
$$n-2r-1+\sum e_i$$
intersecting classes. Repetitions at a vertex are allowed, with zero clipping. Thus $R=0$ detects an existing saving. When the predicted price is correct, the maximum number of **arbitrary** losses always tolerated is $R-1$.

**Finite template theorem.** There is an effectively computable finite list depending only on $k,r$. Each entry gives a bounded number of point-weight lower bounds, a minimum order, and an integer-valued polynomial of degree at most $d-1$. At every order above an effective threshold, $R$ is the minimum polynomial among entries whose bounds can be placed injectively on the points. The list can also be made to recognize every prescribed pattern of losses of size at most
$$J(n)=d\binom{2r+1}{r+1}\binom n{d-1}.$$
Below the threshold a finite table suffices, even with unbounded weights. There is no assumption of Stahl's conjecture.

In particular there are finitely many eventual polynomials, selected just by truncated largest weights. For base demand one the table is eventually constant for any fixed weight profile extended by zeros. The list is a theoretical algorithm and the bounds below are large.

## Proof

Fill all classes having a common point to full stars. Include unused names and choose any center in case of ambiguity. With $a_i$ such stars at $i$, set
$$w_i=1+e_i-a_i,\quad b=\text{number of remaining classes},\quad \sum w_i=b+2r+1.$$
These signed weights express the residual demand as $w(S)-r$. Enlarge remaining classes to maximal intersecting families. They stay nonstars. The exact shortfall is
$$\sum_S (w(S)-r-\#\{j:S\in F_j\})_+.$$
Conversely any such description with $w_i\le1+e_i$ gives a valid palette by reinstating the stars. For prescribed losses compare the summands pointwise. Choosing $2r+1$ weights one, all others zero and $b=0$ gives the bound $J$ by counting extensions of $(r+1)$-sets. We can therefore work throughout with total shortfall at most $J$.

### Bounded signed weights

Write $U=\{i:w_i>0\}$, $u=|U|$, $P=w(U)$, so $P\ge u$, $b\le P$ and the negative mass is at most $P$. Each nonstar is covered by at most $k^2$ pair stars. Fix a member $A$, and for each $x\in A$ fix a member missing $x$. Every member contains some such $x$ and a second point from its corresponding witness.

Suppose first $u\ge4k^4+2$. If $n\le(2k+1)u$, sample a uniform $k$-subset of $U$. Otherwise sample $r+1$ points in $U$ and $d-1$ outside independently without replacement in each part. In either case expected signed demand is at least $P/(2u)$. In the second case use
$$(r+1)P/u-r-(d-1)P/(n-u)\ge P/(2u).$$
The chance of including any given pair is at most $k^2/(u(u-1))$, so expected total coverage by the nonstars is at most $P/(4u)$. Hence the average shortfall is at least $1/4$. In the first regime
$$\binom uk\le4d\binom{2r+1}{r+1}\binom{(2k+1)u}{d-1}.$$
In the second,
$$\binom u{r+1}\le4d\binom{2r+1}{r+1}2^{d-1},$$
since each factor in the binomial ratio $\binom n{d-1}/\binom{n-u}{d-1}$ is at most two. Both give effective bounds on $u$ by polynomial growth.

With $u$ bounded, fix a point of largest weight and sample it together with $k-1$ nonpositive points. Expected shortfall is at least
$$P/u-r-(1+k^2)(k-1)P/(n-u).$$
For $n-u\ge2u(1+k^2)(k-1)$ the last term costs at most $P/(2u)$. The average shortfall is at most $J(n)/\binom{n-u}{k-1}$, bounded effectively since $d\le k$. Thus $P$ is bounded.

For each smaller $n>2k$ summing residual demands and applying Hilton–Milner with $A=\binom{n-1}{k-1}$ gives
$$b\left(\binom{n-k-1}{k-1}-1\right)
\le J(n)+r\binom nk-(2r+1)A.$$
This bounds $b$. Every $w(S)\le b+r+J(n)$. Averaging over sets through a point gives an upper bound on each $w_i$ since the coefficient of $w_i$ in this average is $(n-k)/(n-1)$ after using the known sum. At $n=2k$ complementary pairs give $R=\tfrac12\binom{2k}k$ exactly. Saving a name requires and suffices to lose at least one incidence on each pair.

### Finite description and converse

Each maximal intersecting family consists exactly of the $k$-sets meeting all members of a minimal defining subfamily. For each defining member $A_i$, minimality gives a $k$-set $B_i$ missing it and meeting every other defining member. In a random permutation the events that all of $A_i$ precede all of $B_i$ are disjoint, by the two cross intersections. Thus there are at most $\binom{2k}k$ defining members. This is the Bollobás set-pairs argument.

Take as special points all nonzero signed weights and all points of the defining members. Their number $m$ is at most $2P+bk\binom{2k}k$. Outside these points the signed weight is zero. Once $n\ge m+2k$, membership depends only on the trace $T$ on the special points. The accepted traces in each class intersect pairwise, including with themselves, since disjoint traces could be extended with disjoint ordinary points. Conversely any such trace families lift to intersecting classes. We may require empty common intersection in each family since these classes were nonstars.

Enumerate these bounded signed vectors and trace families with the indicated sum. Require point weights at least $(w_i-1)_+$ at the special points. If $c(T)$ counts accepting classes, the polynomial is
$$\sum_{|T|\le k}(w(T)-r-c(T))_+\binom{n-m}{k-|T|}.$$
The same positive part gives the minimum loss at **each** extension of $T$. Filter entries of degree greater than $d-1$ once they exceed $J$ permanently. This is effective by polynomial comparison. Conversely each retained placement realizes its shortfall by the star construction above. For smaller orders use direct enumeration of the bounded signed vectors and $b$ classes. All thresholds on the input weights are finite. This proves both directions.

## The first three residues

For all sufficiently large $n$, uniformly over all point weights:

* $r=0$ gives $R=\binom{n-1}{k-1}$ at every order by Erdős–Ko–Rado and dropping one star.
* $r=1$ gives exactly
$$R=3\binom{n-4}{k-2}+4\binom{n-4}{k-3}+2\binom{n-4}{k-4}-\sum_{i=5}^{k+1}\binom{n-i}{k-i+1}.$$
* $r=2$ gives
$$R=9\binom n{k-3}+O_k(n^{k-4}).$$
For $k=3$ this means exactly nine eventually. Binomials with negative lower index are zero.

For $r=1$ no singleton trace has a deficit by the degree bound. A nonstar cannot accept a singleton trace. Thus positive weights are one and $u\ge b+3$.

On positive points the pairs accepted by a class form a star, triangle or empty family. Strip star classes one at a time together with their center, treating an empty pair family as a star. If $j$ classes remain, there are at least $j+3$ points and at most $3j$ covered pairs. Thus at least $\binom{j+3}2-3j\ge3$ pairs are missed. This counts towards the coefficient of $\binom n{k-2}$, so only equality can compete eventually with the construction below. Equality requires $u=b+3$, no negative weights, $j=0$ or 1, at most three missed pairs in all. The remaining three or four points already account for all three misses. Every center must therefore have its pairs to the terminal points covered. In the four-point case the terminal triangle cannot cover any such pair. To see that no other center can supply one, work backwards. The last center's star on the points then present has at least three leaves, so every pair it accepts anywhere uses that center. Inductively the later classes cannot cover pairs from the current center to the terminal points, and earlier classes had all their then-present pairs through their own centers. Thus each center has all terminal leaves, and all pairs between centers are covered.

Orient a tournament on the centers by assigning each pair to one of its covering centers, pointing from that center to its leaf. Write $v=3$ or $4$ for the terminal order. If center $i$ has outdegree $s_i$, every class member avoiding it must contain all $v+s_i$ assigned leaves. Compare to paying one full star per center, plus the terminal triangle class if present. The terminal class accepts only traces containing two triangle points. The baseline deficit for $v=3$ is $3\binom{n-3}{k-2}+2\binom{n-3}{k-3}$. For $v=4$ it is the three terms before the sum in the formula, smaller by $\binom{n-4}{k-3}$. Each center can improve this by at most
$$f(s_i)=\binom{n-1-v-s_i}{k-v-s_i}.$$
Also $v+s_i\le k$ by nontriviality. The function extended by zero past this cutoff is convex by Pascal's identity. The transitive tournament maximizes the sum: the largest $a$ outdegrees sum to at most $\binom a2+a(b-j-a)$, the transitive value. Apply convexity under majorization, then extend the transitive list by zeros of the function until all positive terms have been included. For either terminal choice the resulting lower bound is the displayed formula.

Attain it with three terminal points and $k-2$ centers in transitive order. Each class takes every set containing its center and a later point (terminals last), plus all sets containing all later points. These classes intersect internally. Whenever the baseline has positive deficit all the through-center payments are retained. Each extra payment avoiding a center contains all terminals, and two such extra payments cannot occur on the same set. With fewer than two terminal points the centers cover the required demand, since only the last selected center could fail to contribute. The remaining points receive signed weight zero. This proves exactness.

### Projection to smaller rank

For $r\ge1$ take the special points and add enough zero-weight points to reach at least $2(r+1)$. A set of size $r+1$ takes the classes accepting its special trace. They are intersecting, and adding back stars of multiplicities $(1-w_i)_+$ gives a cover at rank $r+1$ with marks $(w_i-1)_+$ and exactly one name below the predicted price. Indeed the sum identity for $w$ is unchanged. Shortfalls on smaller traces vanish by the degree bound. Hence the coefficient of $\binom n{d-1}$, namely the sum of shortfalls on special traces of size $r+1$, is at least the universal base-one distance at rank $r+1$. When $d=1$ this comparison is tautological.

For $r=2$ the required universal distance at rank three is **nine**. To prove this, a cover on $m$ points with mark mass $E$ and $m-5+E$ classes tolerating eight losses would reduce by star deletion to six points or a nonstar cover. Six points have ten complementary pairs. On $m\ge7$ Hilton–Milner gives size at most $3m-8$, hence a deficit at least
$$\binom m3-(m-5)(3m-8)+E\left(\binom{m-1}2-(3m-8)\right).$$
The first term after subtraction is $9,8,8,10$ for $m=7,8,9,10$ and increases thereafter. The coefficient of $E$ is at least two. Only unmarked orders eight and nine need attention. All classes would have to attain equality and be mutually disjoint. By the classical Hilton–Milner equality classification for triples they are either triangles (two of a fixed triple), or a center with an exceptional triple and all triples through the center meeting it. Two such families whose specified triples overlap share a member. For two centered families use the centers and a common point, filling freely for equal centers. For a triangle and a centered family take the center, a common point and another triangle point, filling if necessary. Two triangles are immediate. Disjointness would require $3(m-5)>m$ points.

For the matching leading coefficient choose seven positive unit weights, two disjoint triples on them and one class per triple taking sets containing at least two of its points. No smaller trace is deficient, and on the seven points exactly $35-2\cdot13=9$ triples are missed. This proves the estimate uniformly in all input weights. At rank four the construction costs $9n-37$ losses.

For $r=3$ the [unrestricted four-set theorem](distance.md#theorem) gives leading coefficient **27**. For equality take ten positive unit weights and the three disjoint triangle classes in the [sharp restricted theorem](triangle-radius.md). On traces of size at most three the demand is nonpositive. At size four exactly 27 sets are uncovered.

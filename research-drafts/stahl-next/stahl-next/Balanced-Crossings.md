# Balanced crossings of one exceptional color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## An odd walk suffices without closure of all swaps

Assume just the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Join active misses by swaps and by crossings. Thus a swap
is a single exchange between active misses. At a crossing
$$
                  C=A+x,\qquad D=B+x
$$
the ground set partitions into $A,B,\{x\},T$, with
$T=\{t_1,t_2,t_3\}$ and $A+t_l,B+t_l$ colored $l$ for each
$l$. These are exactly the active outcomes of the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
We omit transitions ending in inactive misses.

Consider a connected component $\mathcal C$ of this graph
in which all partial lists of **all** missed replacements
have a common color $i$. This includes the case when there
are no partial lists. The
[partial list theorem](Partial-Lists.md#one-color-for-all-partial-lists)
imposes this condition within each individual swap component.
Here we ask for one choice of $i$ throughout $\mathcal C$.

**Theorem.** If $\mathcal C$ has a closed walk with an odd
number of crossings then there are at least 90 misses.
In fact it suffices that one crossing be balanced in the
sense below. There is no restriction on inactive misses,
even along the walk. No coverage assumption away from active
misses is needed.

## Two fixed blocks

Let $j,k$ be the other two colors. At a crossing set
$$
 R_{C,j}=\{z\in C:B+z\text{ has color }j\},\qquad
 R_{D,j}=\{w\in D:A+w\text{ has color }j\}.
$$
Define the analogous sets for $k$. The crossing is **balanced**
when $|R_{C,j}|=|R_{D,j}|$ and $|R_{C,k}|=|R_{D,k}|$.

The exterior class of color $j$ at $C$ is $R_{D,j}+t_j$,
since $M_x(C)$ avoids $T$ and can use only color $i$ if
nonempty. Moreover every point $z\in R_{C,j}$ swaps to $t_j$
by the three-way rule. Conversely no $z\in C-R_{C,j}$ has
a missed replacement of color $j$. Indeed such a list would
be full, so $B+z$ would be inactive. At the active $B+x$
the [rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
would give extension color $j$ to $z$. But $M_x(D)$ avoids
$T$ and therefore cannot include a point of color $j$.

It follows that the support $S_j$ of color $j$ in the swap
component of $C$ is exactly
$$
                  S_j=R_{C,j}\cup R_{D,j}\cup\{t_j\}.
$$
Indeed every interior point in this support must have a full
list of missed replacements of color $j$ by the
[eligibility argument](Swap-Shadows.md#proof).
The displayed formula is symmetric, so this is also the
support in the swap component of $D$. The same holds for
$k$. These two blocks are thus fixed throughout $\mathcal C$.

Both blocks admit **full active layers**. Here are details
ensuring that the possible inactive exchanges do not interfere.
Exchange $t_j$ with any $w\in R_{D,j}$. This keeps $C$,
replaces $B$ by $B'=B-w+t_j$, and gives an active $D'=B'+x$
since $A+w$ is colored. The extension colors on $C-x$ at
$D'$ agree with those at $D$ by
[adjacency](Partial-Lists.md#moving-a-representative).
As $M_x(D')$ avoids the new transversal, all $B'+z$ with
$z\in R_{C,j}$ have color $j$. On $C-R_{C,j}$ the previous
statuses persist by the three-way rule since their lists
avoid color $j$. The $D$-side statuses follow with $A$ fixed.
Symmetrically $t_j$ may exchange places with any point of
$R_{C,j}$. The same moves apply independently in color $k$.
They realize every distribution in both blocks.

Thus in each swap component every member occurs with all
choices of its two intersections of the prescribed sizes
with $S_j,S_k$. Indeed at a crossing we just proved this
for its endpoints, and the
[swap product](Full-Factor.md#the-product) makes the factors
independent of all other choices. Every swap component in
$\mathcal C$ has an incident crossing since we assume at
least one in $\mathcal C$.

## Folding the remaining layer

The sizes $b_l=|C\cap S_l|$ for $l=j,k$ are constant under
swaps and go to $|S_l|-1-b_l$ on crossing. Thus an odd
closed walk forces
$$
                  |S_l|=2b_l+1\qquad(l=j,k).
$$
One balanced crossing gives the same conclusion. In either
case put $S=U\setminus(S_j\cup S_k)$ and $m=5-b_j-b_k$.
Then $|S|=2m$, with $1\le m\le5$ since a crossing keeps
one point outside both blocks.

Take the graph on complementary pairs of $m$-sets in $S$,
adjacent when some representatives differ by a single
exchange. Let $\mathcal A$ consist of the vertices with an
orientation $X=C\cap S$ for some $C\in\mathcal C$.
Write $a=|\mathcal A|$ and $b$ for the number of vertices
outside $\mathcal A$ adjacent to it. We claim that the total
number of misses is at least
$$
              (a+2b)\binom{2b_j+1}{b_j}\binom{2b_k+1}{b_k}.
                                                                  \tag{1}
$$

The active orientation already gives all the choices in both
other blocks. At a boundary vertex take its orientation
$F=X-x+t_i$ neighboring one of these active orientations.
Choose any member $C$ with this $X$, and take representatives
$t_j,t_k$ outside $C$ in their blocks. Then $t_i$ is of color
$i$ at $C$. Neither $C-x+t_i$ nor $B+x$ can be active:
either would join the same component by the three-way rule,
with intersection $F$ or $S-F$ respectively. Thus **both**
are missed. Varying $C$ gives every other-block choice for
$F$, and varying the representatives as well gives every
choice for $S-F$, proving (1).

## The neighborhoods of folded Johnson graphs

For $m\le3$ this graph is complete, since at least one
orientation of a pair is within one exchange of any other
vertex. Thus $a+2b$ is at least the whole graph size,
respectively $1,3,10$. The minimum products of the other
two layer sizes are respectively $100,30,9$, sufficient
in (1).

For $m=4$ the graph has 35 vertices and degree 16. Its
adjacency matrix $L$ satisfies
$$
                       (L+I)^2=9I+8J,
$$
where $J$ is the all-ones matrix. For $m=5$ there are 126
vertices and degree 25, and
$$
                       (L-2I)^2=25I+4J.
$$
Indeed at distance one in the ordinary Johnson graph the
number of common neighbors is $2m-2$, from keeping the
intersection or staying inside the union. At distance two
there are four. In the folded graph the opposite orientation
also contributes four at distance two when $m=4$, and gives
no other extra terms in either dimension.

Applying $L+I$ or $L-2I$ to the indicator of $\mathcal A$
gives a vector supported on at most $a+b$ entries. The
coordinate sum is $17a$ or $23a$ respectively, so
Cauchy–Schwarz gives
$$
 a+2b\ge
 \begin{cases}
   578a/(9+8a)-a & m=4,\\
   1058a/(25+4a)-a & m=5 .
 \end{cases}
$$
The first expression is concave on $[1,35]$ and at least
33 at both ends. The remaining layer product is 3.

For $m=5$, $a\ge6$. Indeed here $C=X$ and every exterior
$t\in S-X$ has color $i$ at $C$. A colored facet of $C+t$
is $C-x+t$ for some $x$, giving a crossing to the opposite
orientation of $X-x+t$. The five choices of $t$ give distinct
folded neighbors since any two of the indicated sets intersect
in at least three points. Now the second expression is concave
on $[6,126]$ and at least 90 at both ends. This proves the
theorem.

# Transferring marks through a pivot

**Jason Gray and Nick Etz**

Research, proof and writing assisted by OpenAI models. Sol supplied
the middle-set filters, the local obstruction, the repair of one
group of rows and the unmarked-anchor alternatives. The ordered
transfer below repairs all groups on the same side of the pivot
simultaneously.

[Two lifts](Stahl-Unrestricted-Appendix.md#6-rewiring-the-two-lifts-without-preserving-all-bare-occurrences)
· [Preserving bare occurrences](Bare-Contraction.md#what-can-be-kept-in-a-contraction)
· [The common core](Junta-Descent.md#the-exterior-consists-of-exact-stars)

## The two sides of a marked contraction

Use $n=2k+h$, nonnegative integral marks of sum $W$, exact lists of
size $u+e(S)$ and a finite palette. Here $u\ge1$ and disjoint sites
have disjoint lists. Delete $x,y$, write $M=N-\{x,y\}$, and let
$A$ range over the $(k-1)$-subsets of $M$. Move just the two deleted
weights by placing nonnegative integral increments $p_i$ on $M$ summing to
$e_x+e_y$. Write $d_A=u+e(A)+p(A)$. Assume the palette has room
for every $d_A$, as at the prices here.

**Ordered transfer, any width.** Order the actual names once. From
each list $P_{A+t}$ with $t=x,y$ remove the first names or add the
first missing names until the size is $d_A$. Write the results
$X_A,Y_A$ respectively. Then
$$
                 A\cap C=\varnothing\ \Longrightarrow\
                              X_A\cap Y_C=\varnothing .
$$
Indeed the original lists are disjoint. The two signed reductions
sum to $p(M\setminus(A\cup C))\ge0$. Hence at most one list grows
and the other shrinks at least as much. Each added name lying in
the other list is among the first names removed there. This is the
[trim-or-fill operation](Residual-Clauses.md#any-witness-extends-to-larger-ranks-by-a-single-core-preserving-map)
applied in the **palette**, allowing unequal reductions including
opposite signs. No optimization or compatibility between individual
row choices is needed for this conclusion.

All choices of one of $X_A,Y_A$ now give the right cardinalities.
Forbid choosing two intersecting $X$ lists at disjoint rows, and
likewise for $Y$. This is a two-literal formula. More generally,
pair the lists in **any** bijection matching common entries. Choose
an end of each pair, forbidding same-side collisions at disjoint
rows. This gives the exact implication criterion of [switching two
links](Link-Conflicts.md#why-arbitrary-switching-is-legitimate)
with **arbitrary** anchor marks and arbitrary redistribution. A
failed pairing need not rule out other pairings or other rewrites.

### A whole pivot layer for free

Now move all the deleted marks onto one point $p\in M$. Put
$R=M-p$, and use $A\subset R$ for rows off $p$, $B=H+p$ for rows
through it. Write $J_B=R\setminus H$. For the first orientation use
$$
  T_A=P_{A+x}\setminus\{\text{first $e_x$ names in this list}\},
  \qquad
  D_B=P_{B+y}\cup\{\text{first $e_x$ names outside this list}\}.
$$
Then **all** $D_B$ work together and avoid **all** $T_A$ on disjoint
rows. The $D_B$ can each use their own set of added names. They
impose no cumulative cost greater than $e_x$ at any $A$ in any
number of the groups $A\subset J_B$. One can also use the reversed
orientation with a second, independent order. Mixed orientations
of disjoint rows off the pivot are safe because both lists there
only shrink. Rows through the pivot always intersect.

This pays all the through-pivot demands. The issue now is to keep
the off-pivot choices disjoint **among themselves**. A sufficient
criterion using the saving price follows.

## Width two forces a repair supported on separated groups

Assume $h=2$, palette size $W+2u+1$ and $k\ge4$. Use increasing
complementary middle readings $P_Z$ at size $k+1$ extending the
site lists, by extending the names to maximal intersecting families.
At each $A$ consider
$$
 F_A=(P_{A+x}\cap P_{A+p+y})\ \cup\
             (P_{A+y}\cap P_{A+p+x}).
$$

**Filter lemma.** $|F_A|\ge d_A$. In fact at least one intersection
has that size or more. Write $T=A+p$. The losses from $P_{A+x}$
and $P_{A+y}$ in the respective intersections are disjoint, since
the middle filter for each contains the other's original list.
Both losses avoid $P_T$ by filtering, and $P_{M-T}$ by the
original disjointness. Those two disjoint site lists leave just
$e_x+e_y+1$ names. Hence one of the losses is at most the
corresponding deleted mark.

For disjoint $A,C$ off $p$, $F_A$ avoids **both** original lifts
of $C$. Opposite single anchors are already safe. For the same
anchor, the middle filter at $A$ is disjoint from the single lift
of $C$. All $F_A$ and $T_A$ also respect every old bare occurrence
on $M$ by their single lifts. No analogous preservation is assumed
for the additional entries of $D_B$.

Fix the $D_B$ above. Choose any $d_A$ entries of each $F_A$. Call
$H$ bad if at least one of those choices on $A\subset J_{H+p}$
meets $D_{H+p}$. Switch every row belonging to at least one bad
group to $T_A$, once even if it lies in several.

**Simultaneous repair theorem.** If the bad $H$ form a 2-intersecting
family, this gives the full smaller marked coloring. More precisely
any failure requires two bad $H,G$ with $|H\cap G|\le1$, disjoint
rows $A\subset J_{H+p}$, $C\subset J_{G+p}$ and an actual name
surviving both ordered deletions on $A+x,C+x$.

Indeed the $D_B$ are now respected on all disjoint rows by the
ordered transfer. Every unchanged row avoids every disjoint row by
the filter lemma. And disjoint switched rows would be contained in
$R\setminus(H\cap G)$ of size $2k-1-|H\cap G|$, forcing the bound.
This includes one bad group since $|H|=k-2\ge2$. The result works
with **no restriction on any mark**. In particular when $e_x=0$
there are no additional entries of $D_B$ and the full operation
also preserves every old bare membership.

### Exact test for using some of the safe names

For the same order and $D_B$ put
$$
 F'_A=F_A\setminus\bigcup_{H\subseteq R\setminus A}D_{H+p},
 \qquad b_A=(d_A-|F'_A|)_+,\qquad U_A=T_A\setminus F'_A ,
$$
with $|H|=k-2$ in the union. Use as many as possible of the safe
names $F'_A$. For each name $c$ put an edge between disjoint
occurrences of $c$ in the $U_A$. To finish using these lists it is
necessary and sufficient to cover all edges by deletions of at most
$|U_A|-b_A$ occurrences at each $A$. Indeed the safe entries
conflict with nothing in the allowed lists at disjoint rows.
The retained entries on all the other lists must be independent
and supply the remaining demands. One may trim afterwards.
In particular the rows needing a switch can be restricted to
$b_A>0$.

## Why a filter alone does not suffice

Without fixing the $D_B$, lists $Q_A$ of the right sizes and proper
on the rows off $p$ extend across $p$ **exactly** when
$$
                \left|\bigcup_{A\subset J_B} Q_A\right|
                         \le e(J_B)+u+1 \qquad\text{for every }B .
$$
This is the palette size minus $d_B$. All through-pivot lists can
use arbitrary remaining names since they meet at $p$. In general
width the same equivalence holds with the actual palette size
minus $d_B$ on the right.

Here is a partial family at width two and saving palette size with $u=1$ showing that **even one** of these inequalities can fail for every choice of subsets of the filters. The family only specifies some sites. It includes every facet of the two complementary middle readings used by each off-p row over one fixed residual test.

Take rank $k\ge6$, disjoint $H,J$ of sizes $k-2,k+1$, and three points $x,y,p$. Set $e_p=1$, with all other marks zero, and use names $o,a,b,d$. In this example only, write $J=L\sqcup R$, both of size at least two, using $R$ for the right class. For $E\in\binom J2$ let $A=J-E$. When $E$ is in $L$, in $R$, or crosses respectively, use
$$
(P_{A+x},P_{A+y})=(\{o\},\{a\}),\quad(\{b\},\{o\}),\quad(\{o\},\{o\}).
$$
Always set $P_{A+p}=\{a,b\}$ and $P_{H+E}=\{d\}$.

Set $T_E^t=H+t+E$ for $t=x,y,p$. Their palettes are
$$
\begin{array}{c|ccc}
& E\subset L&E\subset R&E\text{ crosses}\\ \hline
T_E^x & \{d,o\}&\{d\}&\{d\}\\
T_E^y & \{d\}&\{d,o\}&\{d\}\\
T_E^p & \{b,d\}&\{a,d\}&\{a,b,d\}.
\end{array}
$$
Assign the complementary palette to each opposite middle set $A+\{x,y,p\}-t$. On the opposite pair $J,U=H+x+y+p$ use $\{o\}$, $\{a,b,d\}$.

The remaining facets receive the following exact lists.

* Every $J-i$ gets $o$. At $U$ the facets removing $x,y,p,h$ respectively receive $\{a,d\},\{b,d\},\{d\},\{a,b\}$, for $h\in H$.
* The sites $H+x+i,H+y+i$ get $d$. The site $H+p+i$ gets $\{b,d\}$ for $i\in L$ and $\{a,d\}$ for $i\in R$.
* For each $h\in H$, the sites $H-h+x+E,H-h+y+E$ get $d$, except that for one fixed $h$ use $o$ in the $x$-site when $E\subset L$, and in the $y$-site when $E\subset R$. At $H-h+p+E$ use $\{b,d\}$ if $E\subset L$ and $\{a,d\}$ otherwise.
* For each $F\in\binom J3$, the site $J-F+x+y$ gets $o$, while $J-F+p+x$ and $J-F+p+y$ get $\{a,b\}$.

These lists meet the demands exactly. The half containing most of $J$ intersects itself because every site there has at least $k-2$ points of $J$, and $2(k-2)>|J|$ for $k\ge6$. The other half intersects itself because each site contains all but at most one point of $H$. In cross-half disjointness checks $d$ never occurs on the $J$ side. A site $H+p+i$ avoids the names of every potentially disjoint $A+x,A+y$ because these have a hole at $i$. Its list contains no $o$. For $H-h+p+E$, disjointness from $A+x,A+y$ requires precisely the same $E$, and its displayed list avoids those colors. The altered $o$-site on $H-h+x+E$ with $E\subset L$ meets every $J$-facet with anchor $x$. A potentially disjoint $A+y$ must have those two holes and gets $a$. The remaining potentially disjoint $J$-side sites either meet its two hole points or have palette $\{a,b\}$. The $y$-site case is symmetric. The $U$-facets meet all two-anchor $J$-side sites. Disjointness from a one-anchor site with anchor $t$ needs $U-t$, whose displayed list avoids the one-anchor color. All facet inclusions follow from the tables. Since any disjoint middle and site leave one unused ground point, the site is a facet of the opposite middle, so these checks cover middle-to-site as well. Disjoint middle sets are complementary.

The filtered candidates $P_{A+x}\cap P_{A+p+y}$ and $P_{A+y}\cap P_{A+p+x}$ have union the singleton $a,b,o$ in the three cases respectively. In the first two cases one branch is empty. Hence every choice gives union $\{a,b,o\}$, larger than $e(J)+2=2$. The altered facets force the $o$ readings in $T_E^x,T_E^y$, so the failure does not disappear by changing those complementary extensions.

Add any number of actual point stars to each point. The filtered palettes acquire exactly the stars centered in $A$, since the star at either deleted anchor is rejected by the opposite lift and the pivot star is absent at the single lifts. Each row still has one forced extra name and the union has $e(J)+3$ names. Thus the example includes arbitrary positive and nonuniform marks obtained this way.

There is an alternative rewiring for this one batch. Use the old $x$-lift on all $L/L$ and crossing rows, and the old $y$-lift on $R/R$ rows. The extra name is then $o$ throughout, and $H+p$ can take $\{a,d\}$. Run [the checker](pivot_obstruction.py) with `leancap-run python3 -B pivot_obstruction.py`. With $|L|=2$ it verified all specified demands, facet inclusions, disjoint pairs, the forced union and the alternative choices for ranks six through ten.

## A complete order test on one side

There is an exact way to choose the order if every off-pivot row
is to use $T_A$. This part works at every width. It uses occurrences
and the number of names on each row, without the pivot lists as
extra constraints. Those lists are filled afterwards.

Start with every name in $C$. Remove a name $c$ if there are **no**
disjoint off-pivot rows $A,A'$ satisfying
$$
 c\in P_{A+x}\cap P_{A'+x},\qquad
 |C\cap P_{A+x}|>e_x,\qquad |C\cap P_{A'+x}|>e_x .
$$
Place the names removed first **last** in the order. A full order
works if and only if the process reaches the empty set. If it stops
early, the final $C$ is the unique largest subset in which each
name has such a pair.

Indeed when removing $c$, all still remaining names will precede it.
It will survive deletion at $A$ exactly if $c\in P_{A+x}$ and
$|C\cap P_{A+x}|>e_x$, where $C$ still includes $c$. Hence every
removed name is safe. Conversely, given any nonempty subset in
which each name has a pair, its **last** name in any order survives
at both rows of its pair. No name of such a subset can ever be
removed, by the same monotonicity. This proves the test including
independence of the removal order.

For example, when $e_x>0$ a set of at most $e_x$ names containing
every conflict is harmless. More generally, the stopping test needs
a pair with both rows containing at least $e_x$ others from the
**same set** of problematic names, for each surviving name. This is
stronger than an obstruction to a specified order. The test also
works on any fixed subcollection of rows intended to take the
$x$-side tails. If that subcollection depends on the order through
the $D_B$, it cannot be chosen separately without rechecking
compatibility. The simultaneous repair theorem and the order test
are sufficient routes to a smaller coloring. A failure of either
test alone gives no lower bound for unrestricted rewrites.

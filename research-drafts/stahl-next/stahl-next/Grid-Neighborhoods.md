# Missing colors in the disjoint-pair grids

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Monochromatic grids need both colors

Suppose three intersecting families of five-sets on twelve
points are green, red and blue, with green meeting a pair $I$
and red meeting a disjoint pair $J$ in every member. Keep one
label per covered site. Use the [disjoint-pair test](Disjoint-Pairs.md#theorem)
on the other eight points $V$. In particular for each triple $Q$
of $V$ the block consists of
$$
          Q+i+j\quad (i\in I,\ j\in J),\qquad V\setminus Q.
$$
The first four sites are the grid. Let $F_G,F_R$ be the triples
with a fully covered block and a grid entirely green or entirely
red, respectively. Put $F=F_G\cup F_R$ and $f=|F|$.

**If either $F_G$ or $F_R$ is empty, there are at least 90
uncovered sites.** This holds on the 560 sites in the test
alone. In particular every improvement on 90 requires both
colors of full monochromatic grids in every choice of retained
labels. In fact each color must have a fully covered block in
which all four grid sites are covered exclusively by that color.
Otherwise choose an alternative label at one cell of each such
grid, independently across blocks.

## Two bounds for arbitrary grids

Write $D$ for the loss on the 560 sites. On each four-set $C$
of $V$ let $g,r,b$ count green, red and blue among the four
extensions $C+t$ for $t\in I\cup J$, and write $u=g+r$.
Use families
$$
 A=\{u\ge2\},\quad X_1=\{gr>0\},\quad X_2=\{gr=4\},
 \qquad B_j=\{b\ge j\}.
$$
Write $S(Y)$ for triples disjoint from some member of $Y$.
As in [the earlier test](Disjoint-Pairs.md#two-projections-to-nine-points)
take scores $s,t$ at each complementary cut of four-sets using
the two pairs $(X_1,B_2),(X_2,B_1)$ respectively. Each score
is the maximum number of sides assigned distinct eligible
labels for that pair. The first test here allows even $g=r=1$.
Put
$$
 K_1=S(X_1)\cap S(B_2),\qquad K_2=S(X_2)\cap S(B_1).
$$
By [projection to nine points](Disjoint-Pairs.md#two-projections-to-nine-points)
$$
          |K_1|\ge\sum s-40,\qquad |K_2|\ge\sum t-40.
$$

Call a side doubled if $\max(g,r)=2$. Let $c,e,z$ count cuts
having a doubled side, having a side with $u\ge3$, or having
both sides outside $A$, respectively. At each cut write $l$ for
the loss among the eight extensions. Then
$$
 \begin{aligned}
 l+s+t&\ge4,\\
 l+t&\ge3-[\max u\ge3]+[\max u\le1],
 \end{aligned}                                                   \tag{1}
$$
with maxima over the two sides. At equality in the first bound

* a side with $b=0$ is doubled,
* a side in $X_2$ has opposite side with $b=4$,
* if neither side is doubled both have $(g,r,b)=(1,1,1)$.

These are the arithmetic checks in [the script](grid_neighborhoods.py).
Across a cut there are at most two greens and two reds.
If blue occurs on both sides, it must occur once on each at a
common index. In this case one cannot have both a green double
and a red double anywhere on the cut because those doubles
use the two indices of $I$ and the two of $J$.

Let $H$ consist of triples whose grid lacks at least one of green
and red. Let $L\subset H$ consist of those lacking both. Let
$P\subset L$ consist of grids with all four cells blue.
Write
$$
 h=|H\setminus F|,\qquad
 \delta=\sum(l+s+t-4),\qquad m=|F\cap S(A)|.
$$
Then
$$
 \begin{aligned}
 D &\ge 60+h+\delta+|L\setminus P|,                              \tag{2}\\
 D+m &\ge 65-e+\min(70-c-\delta,49).                             \tag{3}
 \end{aligned}
$$

For (2), charge each block one loss for each of
$H\setminus F,K_1,K_2,L\setminus P$ containing its triple.
A block in $H$ can be full only on $F$, since the complementary
site can only be blue. A block in $K_1$ has one cell forbidding
green and red, by the mixed witness. Blue in that cell costs
the complementary site. If also in $H$, at most two cells can
have nonblue labels and at most one can use blue by the $B_2$
witness, costing at least two. On $L\setminus P$ at least two
losses are automatic, and at least four if in $K_1$.
Finally $K_2\subseteq L\setminus P$ since both nonblue colors
are excluded and at most two cells can use blue, costing at
least three. These charges and the projection bounds prove (2).

For (3), use the [block bound](Disjoint-Pairs.md#lower-bounds-on-the-five-site-blocks)
with only $S(A)$ and $K_2$, so that
$$
 D+m\ge |S(A)|+\sum l+|K_2|\ge |S(A)|+65-e+z .
$$
At least $35-c-\delta$ cuts have both sides in $A$ by (1),
so $|A|+z\ge70-c-\delta$. Use the
[shadow bound](Disjoint-Pairs.md#counting-the-extensions)
$|S(A)|\ge\min(|A|,49)$ to obtain (3).

## A strict increment at small size

If $|H|<40$, then $D\ge61+h$. Indeed, suppose $D=60+h$.
Then $\delta=0$, $K_2$ is empty by (2), and $\sum t=40$
by equality in the second projection bound. Thus the projection
covers 96 sites on nine points, including all 56 through
the new point. By the [nine-point inverse](Nine-Inverse.md#the-classification)
there are two forms. If centered, the new point is its center,
since the misses consist of two leaves and two ordinary points. In the
triangle form a miss consists of a triangle point and an
unchosen triple. The unchosen triples cover all six outside
points unless they are precisely all triples on five points.
We address this last possibility below.

In the centered form the projected families away from the
center are the five four-sets containing the leaf triple
and the 35 four-sets using at least three of the other five
points. The first label in the projection is used on exactly
$X_2$, since such a side has opposite side with $b=4$ by (1).
If $|X_2|=35$, then $S(X_2)$ has size 46 and is contained
in $H$. If $|X_2|=5$, then $S(X_2)$ consists of all ten triples
of the five ordinary points. Since $K_2$ is empty, every side
with two or more leaves has $b=0$ and hence is doubled.
Every triple using at most one leaf is disjoint from such a
side and therefore in $H$, giving at least $10+30=40$
triples.

In the exceptional triangle form the new point is the outside
point avoided by every unchosen triple. Thus the chosen triples
are exactly those containing it. Away from it the two families
are the 35 four-sets using at least two triangle points and the
five four-sets on the remaining five ordinary points.
If $|X_2|=35$, then its shadow $S(X_2)$ has size 40.
If $|X_2|=5$, then $S(X_2)$ consists of triples meeting
the triangle at least twice. Thus all sides meeting the
triangle at most once have $b=0$ and are doubled. Every
triple meeting the triangle at all is disjoint from such a
side, giving at least 46 in $H$. This completes the increment.

## All full monochromatic grids green

Suppose $D\le89$ and $F_R$ is empty. The [bound of $95-m$](Disjoint-Pairs.md#theorem)
gives $f\ge m\ge6$. Write $N(F)$ for the triples disjoint from
some member of $F$. Every such triple has no green on its grid,
since each green cell would conflict with the opposite green
cell of a full grid. Thus $F$ is intersecting and
$N(F)\subseteq H\setminus F$. By (2) we have
$|N(F)|\le h\le29$. The Kruskal–Katona lower bounds for the
triple shadow of eight and nine five-sets are 29 and 30,
respectively. Applied to complements these give $f\le8$.
Then $|H|\le37$, so the strict increment gives $h\le28$
and thus $f\le7$.

In such an intersecting triple family on eight points with
$f=6,7$ and $|N(F)|\le28$, all but at most one member contain
some fixed pair $x,y$. The [checker](grid_neighborhoods.py)
starts with a single triple and extends by any triple
maintaining intersection and the neighborhood bound.
Both conditions are inherited by subfamilies. For isomorphism
reduction order points by degree and minimize the image over
all permutations within ties. The counts at sizes two through
seven are $2,7,12,8,3,1$. The last four families pass the pair test.

Put $U=V\setminus\{x,y\}$. All 20 triples of $U$ lie in
$H\setminus F$ since each avoids at least one of the five or
more members $x+y+i$ of $F$. On $U$ take graphs $J_x,J_y$
with edge $ab$ in $J_j$ just if $j+a+b\in H$. Then
$$
 |J_x|+|J_y|\le h-20+1\le9.
$$
Let $J_0$ consist of the pairs $U\setminus C$ for doubled
four-sets $C\subset U$. Any $C\subset U$ of size four is
disjoint from some $x+y+i\in F$, so has no green on its
extensions. In particular $C\in A$ exactly when doubled,
with $r=2$. Each resulting edge is in $J_x\cap J_y$, since
both corresponding triples are disjoint from $C$ and have
no red on their grids. Moreover at least five of the $m$
triples in $F\cap S(A)$ contain $x,y$, so $J_0$ covers at
least five points, one for each such triple. Hence
$$
 |J_0|\ge3,\qquad h\ge20+2|J_0|-1\ge25,\qquad\delta\le4.
$$

Each cut separating $x,y$ with a doubled side contributes
a triangle to $J_x$ or $J_y$, using the three points of $U$
on the opposite side. A triangle in either graph recovers
the cut. In total there are at most three triangles. Indeed
the edge counts are at most $(6,3)$ or $(5,4)$ in decreasing
order. A graph covering at least five points with three edges
has no triangle, and with four edges has at most one. Even
six edges give at most two triangles on such a support,
since three triangles on at most six edges force a complete
graph on four points.

Thus $c\le15+3=18$. Each of the $|J_0|$ cuts from doubled
sides $C\subset U$ has $u=2$ there and no red on the opposite
side, so $e\le c-|J_0|\le15$. Now (3) yields
$$
 D+m\ge65-15+\min(70-18-4,49)=98,
$$
contrary to $D\le89$ and $m\le7$. Exchanging green and red
handles the other case.

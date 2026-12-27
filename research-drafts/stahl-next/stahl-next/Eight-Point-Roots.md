# Simultaneous monochromatic paths with eight points left

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A restriction at one endpoint

Color the $m$-sets of $2m$ points antipodally, $m\ge4$, and assume
there is no one-change geodesic to a complement. Choose any eight
points $D$ and any partition of the rest into $x,\bar x$ of equal
size. A four-set $R\subset D$ is successful if there is a
monochromatic geodesic
$$
                        R\cup x \longrightarrow R\cup\bar x.
$$
The order of exchanges may depend on $R$.

**The successful rows of a fixed color form a clique in
$J(8,4)$.** Hence at most five rows of each color work, and at
most ten altogether. The two families correspond by complementation
in $D$. In particular **two rows at distance two cannot both
work**, whatever their colors.

Write $f(T)=h(T\cup x)$ for $T\in\binom D4$. A successful $R$
satisfies $f(D-R)=1-f(R)$. Every geodesic in $D$ from $R$ to
$D-R$ changes color exactly three times under $f$. Indeed one
change would work after the monochromatic path from $R\cup\bar x$
to $R\cup x$. Define
$$
                 t_R(T)= f(T)+f(R)+d(T,R)\pmod 2
$$
with values $0,1$. Thus $t_R$ has just one change on every such
geodesic and is nondecreasing on every exchange moving away
from $R$. Every exchange removing a point of $R$ and inserting
a point outside $R$ lies on such a geodesic.

## Two incompatible corrections

Suppose two successful rows of the same color have distance two
or three. In the latter case replace the second by its complement.
Interchange colors if needed. We have successful $R,S$ with
$$
                 f(R)=0,\qquad k=d(R,S)\in\{1,2\},
                 \qquad f(S)=k\pmod 2 .
$$
Choose $a\in R\cap S$, $b\in R-S$, $c\in S-R$, and two distinct
points $d,e$ outside $R\cup S$. Form
$$
       X=R-b+e,\quad Y=X-a+b,\quad W=X-a+c,\quad Z=X-a+d.
$$
The distances and corrections are
$$
\begin{array}{c|cccc}
 &X&Y&W&Z\\ \hline
 d(\cdot,R)&1&1&2&2\\
 d(\cdot,S)&k&k+1&k&k+1\\
 t_R&1-f(X)&1-f(Y)&f(W)&f(Z)\\
 t_S&f(X)&1-f(Y)&f(W)&1-f(Z).
\end{array}
$$
If $f(X)=1$, monotonicity from $S$ gives $f(Y)=f(Z)=0$.
But monotonicity from $R$ on $Y\to Z$ then fails.
If $f(X)=0$, monotonicity from $R$ gives $f(W)=f(Z)=1$,
contradicting monotonicity from $S$ on $W\to Z$.

Distance four is already excluded for the same color by
complementation. In a clique, relative to any one member, every
two exchanges to other members share their departing or arriving
point. Thus either all departures or all arrivals agree, giving
at most four further members. This proves the assertions.

## Applying two orders

For the same eight points $D$ fix a matching off $D$. Suppose that
in two rows $R,S$ at distance two the colors on transversals are
quadratic, with the **same** polar graph $V$. Write their formulas
as
$$
        c_F+b_F^\top z+\sum_{i<j} V_{ij}z_i z_j
                  \qquad(F=R,S).
$$
A one-change geodesic exists if in every component $C$ of $V$,
$$
 \sum_{i\in C}(b_R)_i=\sum_{i\in C}(b_S)_i,
 \qquad\text{with common value }|E(C)|\pmod 2
        \text{ if all degrees in }C\text{ are even}.
$$
Indeed use [two orders from one start](Common-Orders.md#the-theorem)
to achieve zero changes simultaneously. The common start is
precisely the $x$ required above. Outside those two transversal
cubes the colors are unrestricted subject to antipodality.

For a coloring $Q_0+\sum_{a=1}^d L_aQ_a$ with affine factors
and quadratic $Q_a$, pair points of equal coefficient vector
off $D$. Whenever $R,S$ have the same sum of coefficient vectors,
the polar graphs agree. In particular suppose there are eight
vectors of odd multiplicity, forming an affine three-space, and
take one point of each for $D$. Each of the fourteen affine planes
has sum zero, and distinct noncomplementary planes meet in two
points. If the common graph on these rows is connected and has
an odd-degree vertex, take one plane from each complementary pair.
Two of the seven vectors $b_F$ have the same sum, giving the
result. If connected with all degrees even, the same argument
works as soon as two noncomplementary planes have the prescribed
sum.

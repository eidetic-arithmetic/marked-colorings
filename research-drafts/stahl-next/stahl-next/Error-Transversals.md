# Comparing arbitrary bounded error lists on opposite faces

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Uniform errors](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Face flags](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces) ·
[The one-error problem](One-Error-Levels.md#a-dimension-bound-independent-of-the-names)

## A cube theorem

At every $x\in\{-1,1\}^d$ give a color $H(x)$ among $c$
possibilities and a set $T(x)$ of at most $K$ names.
Each name belongs to one coordinate $i(a)$, with at most
$A$ names on any coordinate. Take $K,A\ge1$. No condition
is placed on changes of the color or names along edges.

There exist two vertices $x,y$, possibly equal, of the same
color, with $|T(x)|=|T(y)|$, at distance at least $d-b$, such
that
$$
       \sum_{a\in T(x)\triangle T(y)} x_{i(a)}y_{i(a)}\le0 .     \tag{1}
$$
Here we can take $b$ with
$$
       \log(b+1)=O\left(\log(2c)+K^2+K\log(2A)\right).          \tag{2}
$$
An error may move to any other position, and different
errors on one coordinate are counted separately.

We use two ingredients. A bounded set of tests recovers
**exactly the same small transversals** for the families
of error lists on opposite faces. Once we have the same
transversals, a branching argument either inserts a new
common name or forces a large number of independent bit
conditions on one side.

## Short chains of transversal data

For a family $\mathcal A$ of $g$-sets of names record all
sets of at most $M$ names meeting every member of $\mathcal A$.
The empty family has every such transversal. A family
containing the empty set has none.

As $\mathcal A$ increases, the record shrinks, with at most
$$
                          D_g=\binom{M+g}{g}                    \tag{3}
$$
strict changes. Indeed at change $i$ take a lost transversal
$B_i$ and a new member $A_i$ disjoint from it. Then
$A_i\cap B_j\ne\varnothing$ for $i<j$. Pad the $B_i$ to
size $M$ with fresh names. Represent all names by vectors in
dimension $M+g$ with any $M+g$ independent, for example on
the moment curve. The wedges of the $A_i$ are independent,
as wedging against the $B_j$ gives a triangular matrix with
nonzero diagonal. This proves (3). The same proof works on
any chain of nested records by taking unions of the successively
chosen families.

Give a record rank equal to the greatest number of strict
changes from the full record down to it. Along a chain the
rank is nondecreasing and a change of record increases it
strictly. Give each possible record a distinct real code.

## Equal records on opposite faces

Use the integer
$$
                         b=2c\sum_{g=0}^K(D_g+1).                \tag{4}
$$
If $d\le b$ take the same vertex twice. Otherwise work on
the $b$-skeleton of the cube $[-1,1]^d$. For each color
and size $g$, at the center of each nonempty face use the
record of the family of error sets of its corners of that
color and size. For each $j=0,\ldots,D_g$ give two real
coordinates there.

* The first is the indicator of rank at least $j$.
* The second is the code times the indicator of rank exactly
  $j$.

Interpolate linearly on the barycentric subdivision.
By the [skeleton version of Borsuk–Ulam](Exterior-Balancing.md#two-elementary-tools)
all $b$ coordinates agree at some two opposite points.

These points give opposite chains of faces with the same
strictly positive barycentric weights after discarding zero
terms. Along the two chains each first indicator occupies
a terminal interval. Equal total weights imply identical
intervals, so the ranks agree at every position. For each
rank present its record is constant throughout the
corresponding interval on each side. The second tests give
equal codes and hence equal records. In particular at the
largest faces $F,-F$ every color and size has the same
record on both sides.

## Disjoint remainders or a new required name

Suppose no pair satisfies the claim. All opposite-face
pairs have distance at least $d-b$. Fix a color and size
$g$, and write $\mathcal A,\mathcal B$ for the families
at $F,-F$. They have no common member. For any $x$ of
this type in $F$ and $y$ of this type in $-F$ there must
be a name in $T(y)\setminus T(x)$ on whose axis $x,y$
**agree**. Indeed if all those axes move, they offset all
contributions from the equally many names in
$T(x)\setminus T(y)$, giving (1).

Take an integer $L\ge2$ and $M=KL$. Consider all corners
$x$ of this type with $S\subseteq T(x)$ for a specified
set of names $S$, starting at $S=\varnothing$. Omit a
node if no such $x$ exists. No $B\in\mathcal B$ can be
contained in $S$, since then $B=S=T(x)$ by size.
Consider the nonempty remainders
$$
                     \{B\setminus S:B\in\mathcal B\}.
$$

* If fewer than $L$ of them can be pairwise disjoint,
  take the union $U$ of a maximal disjoint subfamily.
  It has size at most $M$, avoids $S$, and meets every
  member of $\mathcal B$. By the equal records it meets
  every member of $\mathcal A$ too. Branch by adding one
  name from $U$ to $S$. This covers every corner at the
  node and increases $|S|$ by one.
* Otherwise choose $L$ pairwise disjoint remainders and
  a witnessing $y$ for each. Keep at least $L/(AK)$ of
  them on disjoint sets of axes by greedy selection.
  Every kept set eliminates at most $AK$ sets including
  itself. Each $x$ at this node must agree with each of
  the kept witnesses on some axis of its remainder,
  by the preceding observation. Only axes free in $F$
  can give such agreements. For a uniform corner of $F$
  these independent requirements have joint probability
  at most
  $$
                   (1-2^{-K})^{L/(AK)}
                           \le\exp(-L/(AK2^K)).
  $$
  Stop at this node.

Every nonempty branch reaches the second alternative by
depth $g$, since a further addition would be impossible.
Hence the uniform measure of all corners of $F$, summing
over all colors and sizes, is at most
$$
                 c(K+1)(M+1)^{K+1}\exp(-L/(AK2^K)).
$$
Take $B=10AK2^K\log(2c+2)$ and $L=\lceil B^4\rceil$.
The displayed expression is below one, since $B\ge 20$,
$M+1\le B^6$ and the logarithm of the prefactor is at most
$B(1+6\log B)<B^3\le L/(AK2^K)$. This contradiction proves
(1). Finally (3) and (4) give
$$
      \log(b+1)=O(\log(2c)+K(K+\log(2A)+\log\log(2c+2))).
$$
Absorb the last term by $K^2+\log(2c)$ to obtain (2).

## The first three units are sublinear for bounded weights

Let $2sn+\Delta$ sign labels on the $n$-cube be opposite at
opposite corners, for integers $s\ge0,\Delta\ge1$. Define
$$
              E(x,y)=d_H(f(x),f(y))-2s\,d_H(x,y).
$$
Let $r$ be the **first distance of excess at least $\Delta$**.
Then, with an absolute constant,
$$
   \boxed{\quad r\ll \Delta n\left(
          \frac{1}{\sqrt{\log(2n)}}+
          \frac{\log(2s+2)}{\log(2n)}\right).\quad}               \tag{5}
$$
This holds also on the Johnson graph of $n$-sets of $2n$
points, measuring input distance in exchanges. Restrict to
any matching cube and use the result there. In particular
it holds for $\Delta=3$ in every
[actual marked extension](Opposite-Slices.md#two-distances).
For fixed $\Delta$, even $s=n^{o(1)}$ gives $r=o(n)$.
No upper bound on an individual exchange is assumed.

Indeed take $r\ge2$, and write $P=\Delta n/r$. Subdivide any
geodesic into pieces of length at most $r-1$. By the triangle
inequality $E(x,y)\le(\Delta-1)\lceil n/(r-1)\rceil$,
and $E(x,-y)=\Delta-E(x,y)$. Thus $|E|=O(P)$ throughout.
Apply the [uniform assignment theorem](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
with all weights $2s$. Keep at most $2s$ of the assigned
names per coordinate, moving the excess names to a separate
list. This list has length $O(P)$. Its full reading gives
a color among $c\le2^{O(P)}$ possibilities. Take as $T(x)$
the errors among the kept names. At every corner there
are $O(P)$ of them.

Apply (1) with $A=\max(1,2s)$ and $K=O(P)$. At the
resulting equal-color pair $x,y$ each kept name with no
error or the same error at both ends pays its predicted
distance. A differing error adjusts that distance by
$x_{i(a)}y_{i(a)}$. Even the full predicted cost is at most
$2s\,d_H(x,y)$, since some coordinates can be short.
Thus $E(x,y)\le0$. Complementing one corner gives $r\le b$.
By (2),
$$
                  \log(r+1)\ll P^2+P\log(2s+2).
$$
For $r\ge\sqrt n$ this implies (5), and smaller $r$ already
satisfy (5).

The only use of the bound on names per axis in this argument
is the greedy passage from disjoint **names** to disjoint
**axes**. Improved control on that step could give sublinear
distance without any weight restriction.

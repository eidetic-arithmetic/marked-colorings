# Monochromatic tight paths for binary quadratic colorings

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A path for each possible endpoint parity

Color the $m$-sets of $2m$ points by $h$ with values in $\mathbb F_2$.
Suppose that on the transversals of **every perfect matching** the
color is a polynomial of degree at most two in the $m$ choices of
endpoints. In particular this holds for any coloring
$$
 h(X)=c+\sum_{i\in X}c_i+\sum_{\{i,j\}\subseteq X}c_{ij}
 \pmod 2.
$$
The pair coefficients can be an arbitrary graph. The matching
hypothesis can also be tested by asking that the sum of the colors on
each cube of three disjoint exchanges be zero. Indeed these sums are
the third differences on each matching cube, and every such cube of
three exchanges extends to a matching.

**Theorem.** For each value $p$ taken by $h(X)+h(X^c)$, there is a
shortest path from some $m$-set to its complement with exactly $p$
changes. In particular one pair of equally colored disjoint sets
guarantees a monochromatic geodesic to a complement. An antipodal
coloring has a one-change geodesic in every dimension.

The starting set is chosen in the proof. Even a coloring of the
displayed form need not give the conclusion at each start. For
example, the parity of $|X\cap S|$ with $|S|=m$ even changes on
every exchange of any shortest path from $S$ to $S^c$.

## The sharp order for a monochromatic tight path

On $2k+1$ points, assume the matching hypothesis on every $2k$-point
restriction of a binary coloring of the $k$-sets. Then one can order
$2k$ distinct points so that **all** $k+1$ consecutive windows of
length $k$ have one color. This strengthens the
[one-transition conclusion](Two-Spare-Paths.md#a-tight-path-version)
in this class.

Indeed put the points on a circle and advance the starting position
of a length-$k$ window by $k$ at each step. Consecutive sets are
disjoint and this is an odd cycle of length $2k+1$. Two consecutive
sets have one color. On their union the theorem gives a monochromatic
geodesic to a complement. Write the departing points in order
followed by the entering points in order to obtain the windows.
On $2k$ points the indicator of membership of a fixed point is
already a linear coloring separating the two ends of every such path.

## One restriction suffices for one change

For the one-transition question on $2k+1$ points the other colors
may be arbitrary in either of the following tests.

* Omit a point. If the coloring on the remaining $2k$ points has
  the matching property, apply the theorem for any attained parity.
* Fix distinct points $a,b$ with $k\ge2$. Suppose the coloring of
  $(k-1)$-sets $U$ outside $a,b$ given by $h(U+a)$ has the matching
  property on each balanced restriction. The monochromatic result
  gives a geodesic of length $k-1$ with $a$ present throughout.
  Finish by exchanging $a$ for $b$. In this test it even suffices
  that one balanced restriction has the property and contains two
  equally colored disjoint sets.

Thus for the [antipodal question](Cut-Paths.md#relation-to-instability-in-consensus)
in dimension $m=k+1$ it suffices to know the matching property in
the sets containing **two** prescribed points and missing one
prescribed point, after removing the common points. This follows
by distinguishing one common point as in the
[tight-path equivalence](Two-Spare-Paths.md#a-tight-path-version).

## Which change vectors can a quadratic cube realize?

First fix one matching, label its pairs $1,\ldots,m$, and write its
coloring as
$$
 f(z)=c+b^\top z+\sum_{i<j}B_{ij}z_i z_j
$$
with $B$ symmetric and zero on the diagonal. Regard $B$ as the
adjacency matrix of a graph on the pairs. For an order $\pi$, put
$L_i(\pi)=\sum_{j\text{ before }i}B_{ij}$. On starting at $z$ and
flipping each pair once in this order the change indicators,
indexed by the **pairs**, form the vector
$$
                     b+Bz+L(\pi).                               \tag{1}
$$
Call a component even if every degree in it is even. On such a
component $C$ the sum of the changes is fixed modulo two, equal to
$$
                p_C=\sum_{i\in C} b_i+|E(C)|\pmod 2.
$$

**Order lemma.** These are the only restrictions. Every vector
having the prescribed sum on each even component is attained by (1).

To prove it, for each order $\pi$ let the $i$th column of $W$ be
$$
             \sum_{j\text{ before }i,\ B_{ij}=1}(e_i+e_j).
$$
Build a new order by processing the vertices in order $\pi$ and
placing each at the beginning or end of the list already built.
Putting $i$ first reverses its order relative to all preceding
vertices, adding column $i$ of $W$ to $L(\pi)$. These choices are
independent. Thus we can add the whole column space of $[B,W]$ to
$b+L(\pi)$.

Choose $\pi$ maximizing the rank of $[B,W]$. We have $W+W^\top=B$.
Consequently if $x$ is in the left kernel of $[B,W]$ then also
$Wx=0$. Suppose some edge joins two different values of $x$. Take
such an edge $ij$ with $i$ before $j$ at minimum separation. With
all edges directed forward there is no longer directed path from
$i$ to $j$, since one of its shorter edges would join different
values. We can therefore make $i,j$ consecutive without changing
any edge direction, hence without changing $W$. For instance list
all strict predecessors of $j$ other than $i$ first, then $i,j$,
then the rest, in each part respecting the original order.

Now exchange $i,j$. This replaces $W$ by
$W'=W+uu^\top$ with $u=e_i+e_j$. Since $u^\top x=1$, we get
$W'x=u$. The new column space contains $u$ and therefore all the
old columns, while $x$ annihilated the old space and does not
annihilate $u$. This contradicts maximality. Hence $x$ is constant
on each component. The equation $Bx=0$ makes the constant zero on
each component with an odd degree. Conversely the indicator of each
even component is in the left kernel. This proves the lemma.

## Comparing the graphs of different matchings

We use a basic fact about a balanced layer. If a binary function on
the $r$-sets of $2r$ points is affine on every matching cube, then
its difference across an exchange $a,b$ is independent of the
other $r-1$ points. Indeed changing one of these points gives a
square in a matching cube, so the difference stays fixed, and the
graph of the other choices is connected. For $r\ge2$ the differences
on the three edges of any triangle of points sum to zero by choosing
the other $r-1$ points outside the triangle. Thus the differences
are $\lambda_a+\lambda_b$ for point labels $\lambda$, which is
also true for $r=1$. By connectivity the function is a constant
plus the sum of the labels in the set.

Apply this fact to $D(X)=h(X)+h(X^c)$, affine on each matching cube
by cancellation of the quadratic terms. If $D$ varies, choose a
pair $e$ with nonzero difference for $D$ and require our matchings
to retain it. On each such matching the component containing $e$
has an odd degree at $e$, since the linear coefficients of
$f(z)+f(z+\mathbf1)$ are $B\mathbf1$. When $D$ is constant no pair
is prescribed, and every component is even.

For a pair $k=\{u,v\}$ of points take the function on the remaining
balanced layer
$$
               g_k(S)=h(S+u)+h(S+v).
$$
It too is affine on all matching cubes there, since it is a first
difference of a quadratic. Hence, for each $k$, there are point
labels $\lambda^k$ on its outside such that for every disjoint
pair $i=\{a,b\}$ the adjacency in **any** matching containing $i,k$
is
$$
                  B_{ik}=\lambda^k_a+\lambda^k_b.                 \tag{2}
$$
In particular, replacing two pairs $i,j$ by either other pairing
$i',j'$ of their four points keeps the graph on the remaining pairs
unchanged and gives
$$
                B'_{i'k}+B'_{j'k}=B_{ik}+B_{jk}
                \quad(k\ne i,j).                                 \tag{3}
$$

## At most one component with edges

Among the allowed matchings minimize the number of components of
$B$, then maximize the sum of the squares of their sizes. Suppose
$i,j$ are in distinct components $C,F$, neither pair prescribed.
After either replacement on their four points, every component of
$C-i$ has a neighbor among the two new pairs, by (3) at an old
neighbor of $i$. The same holds for $F-j$. Consequently the number
of components cannot increase. Minimality forces the two new pairs
to stay disconnected from one another and to touch no outside
component, since either event would decrease the number.

If $C,F$ both have edges, choose $i,j$ so that $C-i,F-j$ are
nonempty and connected. This is possible even avoiding one
prescribed pair, by taking leaves of spanning trees. Each remainder
must attach to exactly one new pair. Write $i=ab,j=cd$, and name
the new pair containing $a$ first. On changing from $ac,bd$ to
$ad,bc$, its adjacency to $k$ changes by $B_{jk}$ by (2).
This preserves the attachment of $C-i$ and reverses that of $F-j$.
Thus for one replacement both remainders attach to the same pair,
leaving the other isolated. The two sizes become
$|C|+|F|-1,1$, increasing the sum of squares, a contradiction.

## Removing changes on isolated pairs

Suppose there is a component $C$ with edges. Among the optimal
matchings further minimize the number of isolated pairs whose flip
changes color. Such a pair has constant difference on the whole
matching cube. If $j=cd$ is one, take $i=ab$ in $C$ with $C-i$
connected and nonempty, avoiding the prescribed pair. The previous
argument shows that for either replacement one new pair is isolated
and the other attaches to $C-i$. Both replacements keep the
optimized sizes. Because $j$ is isolated, (2) shows that changing
the crossing preserves the attachment of the pair containing $a$.
By naming the ends of $i$ suitably, the two new isolated pairs are
therefore $ac$ and $ad$.

Fix a transversal $T$ of the other pairs. The three isolated
differences for $cd,ac,ad$ are the three pairwise differences among
$$
                 h(T+b+a),\qquad h(T+b+c),\qquad h(T+b+d).
$$
The first difference is one, so one of the other two is zero.
Every other isolated pair keeps its difference, since the old and
new pairings on the four points have a common transversal. This
contradicts the last minimization. Thus all isolated pairs have
zero change.

Now only $C$ needs attention. If $D$ varies, $C$ contains the
prescribed pair and the order lemma lets us realize either zero
changes or a single change anywhere in $C$. If $D$ is constant,
$p_C$ equals this constant, so the same lemma realizes exactly
that many changes.

Finally, if every pair is isolated in the optimal matching, $D$
is constant and no pair was prescribed. Every matching must then
have only isolated pairs by minimality of the component count.
The basic fact above writes $h$ as a constant plus a sum of point
labels. Pair equal labels as far as possible, leaving at most one
mixed pair. This proves the theorem in the last case as well.

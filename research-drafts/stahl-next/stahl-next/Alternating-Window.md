# A one-mark price in every rank from one alternating subsequence

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge2$ and $n\ge 2k$. Put the $N=n-1$ ordinary points
in a linear order and add a mark $v$. Use just the following
$k$-sets.

* An ordinary set containing no three consecutive points needs
  one name.
* The mark with any $k-1$ nonconsecutive ordinary points needs
  two names.

Disjoint sets must have disjoint palettes. The price is exactly
**$n-2k+3$**. Ordinary Kneser coloring and one star give the upper
bound. The lower bound permits omitting every other site, including
the marked sites with only one pair of consecutive ordinary points.

Equivalently, with at most $N-2k+3$ names on the allowed ordinary
sites, there are $k-1$ nonconsecutive points whose complement
sees at least $N-2k+2$ names. Indeed a pair of missing names at
each such complement would supply the marked demands after padding
the palette to $N-2k+3$.

The same price holds in a second version. Forbid the **first
pair** on ordinary sites, replacing the restriction on consecutive
triples by a restriction on **four** consecutive points. Keep the
same marked sites. At $n=2k$ both versions follow from a
complementary pair. Use the odd ordinary positions as one site
and $v$ with the even positions as the other. Below take $n>2k$.

## Keep only faces containing a long alternating subsequence

Set $q=k-1$ and suppose $b=N-2q+1$ names suffice. Choose a single
name $f(S)$ on each allowed ordinary site. Write $P(A)$ for the
names seen on allowed ordinary sites disjoint from $A$. Then
$$
                  |P(A)|\le b-2
       \quad\text{for every nonconsecutive }q\text{-set }A.       \tag{1}
$$

Use the [signed faces and dual cells](rainbow-pairs.md#signed-faces-and-alternating-words)
on the $N$ ordinary points over $\mathbb F_2$. A face $(A,B)$ has
positive points $A$, negative points $B$, and dual dimension
$d=N-|A|-|B|$. Call it relevant if its signs contain an alternating
subsequence of length
$$
                           N-b=2q-1.
$$
**Every enlargement of a relevant face is relevant.** We will give
$d$-chains $F(A,B)$ only on these faces, commuting with reversal,
taking vertices to vertices, and satisfying for $d>0$
$$
                 \partial F(A,B)=\sum_{\rho\gtrdot(A,B)}F(\rho).
                                                                  \tag{2}
$$
The permitted complex has positive names in $P(B)$ and negative
names in $P(A)$, never using opposite signs of one name. It shrinks
under enlargement.

This suffices for a contradiction. For $0\le d\le b$ sum the
chains at the faces of size $N-d$ alternating from positive,
giving $x_d$. All these faces are relevant. The
[alternating-word identity](rainbow-pairs.md#counting-interlacing-pairs)
gives $\partial x_d=(1+\tau)x_{d-1}$ for $1\le d\le b$, where
$\tau$ reverses signs. Indeed every face appearing in this
calculation contains an alternating subsequence of length at
least $N-b$. Thus the parity of the number of alternating
simplices of either sign in $x_d$ is constant, by applying the
same identity on the names. It starts at one since $x_0$ is a
vertex, but $x_b=0$ since there are only $b$ names.

## The only possible obstruction

On faces with an allowed site on at least one side, choose one such
site and use its signed name, compatibly with reversal. Map each
subdivided dual cell by these labels as in the
[ordinary construction](rainbow-pairs.md#images-of-the-dual-cells).
Opposite labels on a flag come from disjoint sites and are compatible.
This gives (2) on those cells.

Fix a relevant face with neither side containing an allowed site.
Interchanging signs as necessary, fix an alternating subsequence
with $q$ points $A_0$ in $A$ and $q-1$ points $B_0$ in $B$.

* $A=A_0$. Any one extra point of $A$ gives an allowed site with
  $A_0$. Indeed distinct points of $A_0$ are separated by points
  of $B_0$, so none can be in a common run of consecutive points
  of $A$.
* $|B|\le q+1$. The points of $B_0$ lie in distinct gaps cut by
  $A_0$. If there are three extra points, two in different gaps
  work with $B_0$. If all three lie in one gap, it contains at
  most one point of $B_0$. Choose two of the three making no
  consecutive triple with that point. At most two of the three
  choices could make such a triple, since among four ordered points
  at most two triples are consecutive.

In particular these faces have size at most $2q+1<N$, so the
vertices were already assigned. Proceed in increasing dimension.
The required boundary in (2) is a cycle by cancellation, using
reduced cycles in dimension zero. If the lists differ, the
permitted complex is a cone. If equal it is a sphere on at most
$b-2$ names by (1). Thus a failure to fill requires
$$
          |B|=q+1,\qquad d=b-2,\qquad P(A)=P(B)=C,\quad |C|=d .
$$
Here and below an empty complex has no nonzero chains in
nonnegative dimensions.

## Removing the middle point

The last case is empty for $k=2$, since every ordinary pair
is allowed in the first version. Otherwise the two extra points
of $B$ form a consecutive
triple with a point of $B_0$ in one gap. Let $x$ be the middle
point of that triple. The set $B-x$ is nonconsecutive. All its
points in different gaps are separated by $A$, and its only two
points in a common gap are separated by $x$. Thus
$$
                              P(B-x)=C
$$
by (1) and inclusion. Also $A+x$ is allowed, since the two
neighbors of $x$ belong to $B$. Its name $c$ lies in $C$.

For each unused $t$, both $A+t$ and $B-x+t$ are allowed by the
same gap descriptions. In particular all immediate enlargements
already use ordinary labels. On the signed sphere of unused
points use the vertex map
$$
                  +t\mapsto +f(A+t),\qquad
                  -t\mapsto -f(B-x+t).
$$
This computes the degree of the required boundary in the sphere
on $C$. Indeed the [flag homotopy](rainbow-pairs.md#both-sides-full)
uses only that these sites lie on the indicated enlarged sides.
More explicitly, on the subdivision choose any vertex of each
nonempty signed face of unused points and use its displayed label.
This map is homotopic to the displayed one by interpolation in each
source face. It is also homotopic to the ordinary labeling, since
on every flag opposite labels from either choice come from disjoint
sites on the largest face.

The displayed map misses $-c$ because every $B-x+t$ misses $A+x$.
Its degree modulo two is zero, also for the reduced zero-sphere.
The required boundary is a top cycle in a sphere, so is zero as a
chain. This completes (2) and the proof.

## A forbidden first pair instead

Let $D$ consist of the first two ordinary positions. Run exactly
the same construction with the second ordinary rule. Keep
$A_0,B_0$ as above. On a face without a site, the side $A$ has
size at most $q+1$, with equality requiring $D\subset A$.
Indeed adjoining any one point to $A_0$ cannot produce four
consecutive points and at most one addition completes $D$.
Likewise $B$ has size at most $q+1$, with equality requiring
$D\subset B$. Adjoining two points to $B_0$ cannot produce
four consecutive points since its points lie in different gaps
separated by $A_0$. If three points are available, two can
always be chosen without completing $D$.

Thus a side $U$ of size $q+1$ is unique. For either $x\in D$,
$U-x$ is nonconsecutive. When $U=A$ this follows from the
separating points of $B_0$ and the fact that the two positions
of $D$ precede every point of $B_0$. When $U=B$, both points of
$D$ precede $A_0$, so $U=D\cup B_0$ with $A_0$ separating the
retained points. In either case $P(U)$ has size at most $b-2$.
If neither side reaches $q+1$, then $A=A_0$, giving the same
bound on one list. Only one bound is needed, since unequal
lists automatically give a cone.

The only possible obstruction therefore has $U$ of size $q+1$
opposite a side $V$ of size $q$, with equal lists of size $b-2$.
Choose $x$ to be the first position. The set $V+x$ is allowed.
Indeed $V$ is $A_0$ or $B_0$ with one point added, hence has
no four consecutive points, and position two is absent. Also
$U-x+t$ and $V+t$ are allowed for all unused $t$. The first
adds a point to a nonconsecutive set without completing $D$.
The second adjoins at most two points to a set separated by the
opposite side and avoids $D$. The missing-vertex argument above
applies with $U-x,V$ in place of $B-x,A$, proving the second
version.

## Consequence for prescriptions

On an ordered ground with one mark, one may discount any collection
of ordinary prescriptions that each contain three consecutive
points, and any prescriptions through the mark that each contain
two consecutive ordinary points. Thus arbitrary disjoint triples
and larger blocks off the mark are allowed, as well as pairs and
larger blocks on the marked side after removing the mark. The
blocks may overlap whenever a single order has the indicated
consecutive runs.

## Three triples through a common point

At rank five there is one useful exception to the interval
condition. On $n\ge12$ points forbid on ordinary sites the
three triples $c+D_i$ where the $D_i$ are disjoint pairs avoiding
$c$. Also forbid any disjoint ordinary four-blocks. On marked
sites forbid these same sets and any further marked traces of
size three. All the further blocks and traces are mutually
disjoint and avoid the seven points of the three triples. Give
every remaining ordinary site demand one and every remaining
marked site demand two. The price is still $n-7$.

Begin the order with $D_1,c,D_2,D_3$, then put each further
block or trace consecutively. Use the relevant faces above with
four points $A_0$ separated by three points $B_0$. In particular
(1) holds. On a face without an allowed ordinary site neither
side can contain an ordinary four-block. Indeed a side containing
it and at least two further points has a site using three points
of that block and two others. A side of size five containing it
cannot have even three points separated by the opposite side.
Thus any side of size at least five contains $c$ and a whole pair,
and has size exactly five. If larger, discard $c$ to get a site.

Only a five-set $U$ opposite a four-set $V$ can have an obstruction.
For smaller sizes either $A=A_0$ or the five-set contains a
four-subset with full marked demand, giving the required palette
bound. For $U=B$ take $x=c$. Then $V=A_0$ has no complete pair
and $V+x$ is allowed. The site $U-x$ with the mark needs two
names, since it avoids $c$ and has at most two points outside
the seven. All $U-x+t$ on unused points are allowed.

For $U=A$, take $x$ to be the point added to $A_0$. Neither
$c+D_1$ nor $c+D_2$ can lie in $A$, since they are consecutive
triples. Hence $c+D_3\subset U$ and $x\in D_3$, as $A_0$
cannot contain both endpoints. Then $V+x$ misses $c$ and has
no full ordinary four-block. Also $U-x=A_0$ has full marked
demand and every $U-x+t$ is allowed, since it still misses $x$
and cannot contain a consecutive triple.

In either orientation $V+t$ is allowed for all unused $t$, since
it misses $c$ and is obtained by adding at most two points to
points separated by the other side. Thus with equal lists of
size $b-2$ we again have $P(U-x)=P(U)$ and the degree argument
uses the missing name of $V+x$. This proves the exception.

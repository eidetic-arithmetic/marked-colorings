# Cofilling the projected squares on the free ground

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Setting and notation

Work on the $n$-sets of $2n$ points. The full binary palette has
edge Hamming distances at most $2s+1$. Among the labels there are
$s$ designated labels per point, called owners at that point. Each
is compared to a fixed signed indicator of the point. Write $Q$
for the expected total number of errors in these comparisons at
a uniform vertex. Assume $Q=o(\sqrt n)$. The notation here concerns
a free slice of [the owner reduction](Concentrated-Owners.md#the-reduction).
No condition at complements is required on this slice.

Write $F$ for a list of $M=O(\sqrt n)$ other labels. We can ignore
any additional labels. Choose a uniform perfect matching, then a
uniform transversal $x$. Equivalently choose $x$ uniform first,
then a uniform matching between $x$ and its complement. For a
fixed matching work on the cube of transversals, with $x^i$
denoting the flip of pair $i$. Write $\mathbb E$ for averages over
the matching and $x$ unless otherwise indicated.

Take a random list $H$ of labels from $F$, independent of the
matching and $x$. Suppose each label is included with probability
at most $p=C/\sqrt n$ and any two distinct labels with probability
at most $p^2$, for a fixed constant $C$. This allows a fixed
number of independent uniform draws when $M\gtrsim\sqrt n$.
Write $W_H$ for any uniformly bounded antisymmetric real function
of an ordered pair of projected patterns, evaluated along oriented
edges of the cube. In particular it vanishes on unchanged patterns.
The function may depend on $H$. We give estimates with constants
allowed to depend on $C$, the bound on $W_H$, and the constant
in $M=O(\sqrt n)$.

## Good and bad edges

Call a matching direction at $x$ bad if some designated comparison
at a moving point changes its error status on this edge. Otherwise
call it good. Let $t_i$ count such moving changes, let $d_i$ count
all changed labels of $F$, and put
$$
                 B(x)=\sum_{i\text{ bad}} d_i.
$$
If $u_i$ counts changes of error status at nonmoving points,
then the designated labels change $2s-t_i+u_i$ times. Hence
$$
            d_i+u_i\le 1+t_i,\qquad
            B(x)\le2\sum_i t_i,\qquad \mathbb E B\le4Q.          \tag{1}
$$
The last estimate counts errors at the two endpoints.
In particular on a good edge changing $F$ there is a single
changed label and all designated errors stay fixed.

Let $k_c(x)$ be the number of good directions changing label $c$
of $F$, and put $K(x)=\sum_c\sqrt{k_c(x)}$. Then
$$
                K(x)\le C_1\sqrt n                               \tag{2}
$$
outside an event of probability $\exp(-\Omega(\sqrt n))$. We may
ignore this event in estimates with polynomial pointwise bounds.

Indeed at fixed $x$ form the $n$ by $n$ array of all exchanges
dropping one point and adding another. In this array retain just
the good entries changing $F$, marked by their single label.
Two entries in the same row or column must have identical labels
if both retained. Otherwise their endpoints would be adjacent
with all designated errors identical and two differing labels
of $F$, an impossibility. Write $N_c$ for the number of retained
entries of label $c$ and $\mu_c=N_c/n$. By Cauchy–Schwarz on the
row and column counts, $\sum_c\sqrt{\mu_c}\le\sqrt n$. Assign
each such entry weight $w=\min(1,1/\sqrt{\mu_c})$, and other
entries weight zero. Then $K\le\sqrt n+Z$, where $Z$ is the
sum of the weights hit by the matching. The sum of all weights
is at most $n\sqrt n$. For any $a>0$ expand $e^{aZ}$ over
subsets of the selected entries, using
$e^{aw}-1\le(e^a-1)w$. A fixed set of $l$ entries is selected
with probability at most $1/(n)_l\le(e/n)^l$, where $(n)_l$
is the falling factorial (use $n!\ge(n/e)^n$ and decreasing
factors). Thus $\mathbb E[e^{aZ}\mid x]\le
\exp(e(e^a-1)\sqrt n)$, proving (2).

We will also need two variants of (2). One may retain the good entries
changing a designated error instead of a label of $F$, also marking
them by their unique changed label. In a row or column two different
such marks must have an arrow between them, pointing to the other
entry's exchanged point if that point owns the changed label.
Indeed otherwise the edge between their endpoints would cost
$2s+2$. As in the [matrix argument](Concentrated-Owners.md#a-matrix-of-changes-at-one-vertex),
discard at most two entries per row and column to restore uniqueness.
The expected number of discarded entries sampled is at most four,
and the same exponential-moment argument for their indicator
bounds their number by $O(\sqrt n)$ except on an exponentially
small event. Thus (2) holds also for these hidden changes.
The other variant fixes one matching edge $j$ and considers good
changes of $F$ simultaneously at $x$ and $x^j$ on the remaining
directions. Retain entries with such a change at both places,
marked by the ordered pair of changed labels. This still has
uniqueness in each row and column, so the sum of square roots
of multiplicities of the ordered pairs is $O(\sqrt n)$ with the
same exception. Condition on the one matching edge and use
uniformity of the remaining matching. A union bound permits
these estimates for all choices of that edge, and (2) at $x$
and all its neighbors.

For an edge field let $|W_H(x)|_2$ denote the Euclidean norm over
directions based at $x$. On good edges use the triangle inequality
over changed labels. On bad edges use the expected number of edges
changing the projection, first directly and then under a square
root. This gives
$$
  \mathbb E_H |W_H(x)|_2
     \le C_2\left(p K(x)+\min(p B(x),\sqrt{p B(x)})\right).    \tag{3}
$$

## The squares with nonzero circulation

Write $dW_H$ for the sum around an oriented square. If this is
nonzero it can be charged at one of the four corners so that,
writing $A_H(x)$ for the Euclidean norm of all such charges at
$x$ over the unordered direction pairs,
$$
              \mathbb E_H A_H(x)\le
                   C_3 (p B(x)+p^2 B(x) K(x)).                  \tag{4}
$$

First, a square with nonzero circulation must have a bad edge
changing the projection. Otherwise all nonconstant projected
steps would be single-label changes on good edges. In the absence
of an immediate reversal or a constant path, four such changes
closing up must form an alternating square in two labels. All
four edges would be good and carry these single changes, so the
four vertices would have identical designated errors.

Here is why this alternating square cannot occur. Add the
Johnson neighbor $Z$ taking both points of the first pair and
neither of the second. Let $R$ be the list of designated errors
that differ in status between $Z$ and the common status on the
square. For each pair of opposite corners $Y,Y'$ the two exchanges
from $Z$ use disjoint pairs of points. Write $R_Y$ for the number
of entries of $R$ owned by points of the exchange $ZY$. The
edge bound gives
$$
                |R|+D_F(Z,Y)\le1+2R_Y.
$$
Summing for $Y,Y'$ gives $D_F(Z,Y)+D_F(Z,Y')\le2$. Equality is
necessary since the two corners differ in two labels. Thus the
labels of $F$ at $Z$ match one of the square patterns. For the
opposite pair with distances one and one, equality forces
$|R|$ even. For the other pair, with distances zero and two,
equality forces $|R|$ odd. This is impossible.

Now if two adjacent bad edges change the projection, charge to
their common corner. For each $H$ the square root of the number
charged there is at most the number of incident bad edges changing
the projection. This supplies the first term of (4). In all other
cases choose a changing bad edge. Some adjacent edge must change
the projection or the two opposite edges just cancel. Such an
adjacent change is on a good edge. Its label must differ from
some projected change on the bad edge. Otherwise the two moves
give an immediate reversal and the circulation is zero. Charge
to their common corner. At a fixed corner, sum over bad directions,
their changed labels and distinct good labels $c$. For each such
choice at most $k_c$ squares can be charged and the two specified
labels are sampled together with probability at most $p^2$.
The triangle inequality gives the second term of (4).

## Incoming and outgoing errors

Let $L=\sqrt n$ and take $D=\lceil L+M\rceil$. Write $e_i(x)$ for the
number of designated errors at the two points of pair $i$,
**truncated at $D$**. Put
$$
            T(x)=\sum_i e_i(x),\qquad b(x)=\sum_i e_i(x^i),
            \qquad V(x)=|b(x)-T(x)|/L.
$$
Then
$$
           B\le 2(T+b),\qquad \mathbb E T=\mathbb E b\le Q,
                    \qquad \mathbb E V^2=o(1).                 \tag{5}
$$
The first follows from (1) for each bad direction, using
$d_i\le M$ whenever truncation intervenes. To see the last
bound, fix the matching, put $D_i v(x)=(v(x)-v(x^i))/2$ and
use the commuting orthogonal projections $D_i$ to get
$$
 \mathbb E_x (b-T)^2=4\sum_{i,j}\langle D_j e_i,D_i e_j\rangle
              \le4\sum_{i,j}\mathbb E_x (D_j e_i)^2.
$$
For the stronger bound needed here use the middle expression,
before applying Cauchy–Schwarz. We have
$\sum_i|e_i(x)-e_i(x^j)|\le1+2t_j$ by (1). If $j$ is bad, the
sum over $i$ of the absolute products of the two differences is
at most $3D t_j$ because each difference is at most $D$. Thus
terms with a bad direction have expected total $O(D Q)=o(n)$.

If $i,j$ are both good, a nonzero product requires that each
edge change the error status of a designated label owned by
a point of the other matching edge. A good direction cannot
change its own moving errors, and can point to at most one
other direction in this way. We bound the expected number of
such mutual pairs by $O(1)$.

At fixed $x$ use the full exchange array with the hidden changes
marked as in the first variant of (2). Each marked cell has a
single direction to which it can point after matching. Hence
the expected number of mutual pairs involving a discarded
cell is $O(1)$. In the remaining array let label $c$ occupy
$r_c$ rows and $l_c$ columns. For a mutual pair of cells marked
$c,d$, the cell marked $c$ must contain the fixed owner of $d$
as one of its exchanged points. There are at most $r_c+l_c$
possibilities for that cell, and at most $r_d+l_d$ for the
other. Since distinct labels have disjoint row and column
supports, the total number of possible ordered pairs is at
most $(2n)^2$. Each is sampled with probability at most
$1/(n(n-1))$. This proves the claim. The absolute products
on good directions are at most one, proving (5).

## Cutting off the edge field

Write $U(x)$ for the total **untruncated** number of designated
errors. Put $\lambda(x)=\min(1,L/U(x))$, interpreted as one at
zero, and
$$
       W'_H(x,x^i)=\min(\lambda(x),\lambda(x^i))W_H(x,x^i).
$$
For $G(x)^2=\sum_i(\lambda(x)-\lambda(x^i))_+^2$ and $u=T/L$
we have
$$
      G^2\le C_4\lambda(x)^2(1+u+V),\qquad
                 \Pr(G\ne0)=o(1).                             \tag{6}
$$
Indeed when $\lambda(x)>\lambda(x^i)$ the difference is at most
$$
 \lambda(x)\min\left(1,\frac{1+2(e_i(x)+e_i(x^i))}{L}\right).
$$
This follows from $|U(x)-U(x^i)|\le1+2t_i$ if neither moving
count was truncated, and otherwise the minimum is one. Square
and use $n=L^2$ and $b/L\le u+V$ to obtain (6). For the
probability bound, $U>L/2$ has probability $o(1)$ by Markov.
At other vertices $G\ne0$ requires some $t_i\ge(L/2-1)/2$,
again of probability $o(1)$ by the count in (1).

The field $W'_H$ satisfies
$$
      \mathbb E_H|W'_H(x)|_2\le C_5(1+\sqrt V)                  \tag{7}
$$
outside the exceptional event in (2), by (3), (5) and
$\lambda\le 2/(1+u)$. More importantly we can write each oriented
square circulation of $W'_H$ as a sum of contributions assigned
to its four corners, such that for $A'_H(x)$ the Euclidean norm
of the contributions assigned to $x$ over unordered direction
pairs,
$$
     \mathbb E\mathbb E_H A'_H=o(1),\qquad
     \mathbb E(\mathbb E_H A'_H)^2=o(1).                        \tag{8}
$$
Use a common orientation of the boundary when adding contributions
to a given square. Multiply the original circulation by the least
$\lambda$ on the square and use the preceding assignment. Its
norm averaged over $H$ is at most
$C\lambda(x)(p B+p^2 B K)$ by (4), which is $O(1+V)$ by (2)
and (5), with mean $o(1)$ by (1).
It therefore tends to zero in second norm as well, since
$\mathbb E V^2=o(1)$ by (5). For each edge of the square,
the additional term multiplies $W_H$ on that edge by the excess
of its endpoint minimum over the square minimum. If positive,
choose the endpoint $x$ adjacent to a corner of minimum $\lambda$
by the perpendicular direction $j$. Assign the term at $x$,
bounding the multiplier by $(\lambda(x)-\lambda(x^j))_+$.
Thus the Euclidean norm of the additional terms at $x$ is at
most $2G(x)|W_H(x)|_2$. After averaging over $H$ this is
$$
         O\big(\lambda(x) (1+u+V)\big)=O(1+V)
$$
by (3), (5), and (6). It tends to zero in second norm by
$\Pr(G\ne0)=o(1)$ and $\mathbb E V^2=o(1)$. The exceptional
event in (2) costs $o(1)$ in all these bounds.

## A directional cofill with two norms

There is a potential $P_H$ and a directed field $R_{H,j}(x)$
satisfying
$$
 W'_H(x,x^j)=D_j P_H(x)+R_{H,j}(x)-R_{H,j}(x^j),               \tag{9}
$$
with
$$
       \mathbb E\mathbb E_H |R_H|_2=o(1),\qquad
       \mathbb E(\mathbb E_H |R_H|_2)^2=o(1).                  \tag{10}
$$
These bounds concern the directed field alone. In particular one
should retain the two different evaluation points in (9).

As in [the cube cofill](Cube-Winding.md#a-cube-estimate-for-forms),
write $w_j(x)=W'_H(x,x^j)$, $\mathcal L=\sum_i D_i$,
$P_H=\mathcal L^{-1}\sum_i D_i w_i$, and
$A_{ij}=D_i w_j-D_j w_i$. The inverse is zero on constants.
We have
$$
            w_j-D_j P_H=\sum_i D_i\mathcal L^{-1} A_{ij}.
$$
The field $A_{ij}$ is half the circulation up to sign, with
opposite signs at neighboring corners. Accordingly by the assignment
in (8) there is a matrix field $C_{H,ij}(x)$ such that
$$
         A_{ij}=D_iD_j C_{H,ij},\qquad
                 |C_H(x)|_2\le 2\sqrt2\, A'_H(x).
$$
Indeed at each corner take twice its signed contribution, with
the sign chosen for the circulation $2A_{ij}$ starting at that
corner, and take zero on the matrix diagonal. Set
$$
             R_{H,j}=\tfrac12\sum_i D_i\mathcal L^{-1} C_{H,ij}.
$$
This gives (9) since the projections commute.

For clarity, for any matrix field $C_H$ on a fixed cube, and
either $a=1$ or $a=2$, one has
$$
  \left\|\mathbb E_H
       \left|\sum_i D_i\mathcal L^{-1} C_{H,i\bullet}\right|_2
  \right\|_{L^a(x)}
  \le \frac\pi2
            \left\|\mathbb E_H |C_H|_2\right\|_{L^a(x)}.        \tag{11}
$$
The position of the expectation over $H$ matters. Take two uniform
cube points $x,y$ with independent coordinate pairs of correlation
$q\in(0,1)$. With $Q_q$ the noise multiplier $q^j$ on Walsh
degree $j$ and $\xi_i=(x_i y_i-q)/\sqrt{1-q^2}$, we have
$$
   \sum_i D_i Q_q C_{H,i\bullet}(x)
     =\frac{q}{\sqrt{1-q^2}}\,
            \mathbb E_{y\mid x}\sum_i\xi_i C_{H,i\bullet}(y).
$$
Jensen bounds the desired norm for the conditional expectation
by the $L^a(x,y)$ norm of
$\mathbb E_H |\sum_i\xi_i C_{H,i\bullet}(y)|_2$. At each $y$
take the expectation over $H$ outside the $L^a(x\mid y)$ norm
by Minkowski. The $\xi_i$ are orthonormal also conditional on $y$,
so the resulting norm is at most $\mathbb E_H |C_H(y)|_2$.
Integrating in $dq/q$ proves (11). Combining with (8) gives (10).

## A bound at the natural corners

The following estimate takes every circulation at **all four**
corners, without redistributing it.
$$
   \mathbb E\left(\mathbb E_H
       \left(\sum_{i<j}|dW'_H(x;i,j)|^2\right)^{1/2}\right)^2=O(1).     \tag{12}
$$
We use the orientation
$x\xrightarrow{i}y\xrightarrow{j}z\xrightarrow{i}v
\xrightarrow{j}x$ for a square. A step is active if the projected
pattern changes, irrespective of whether its cochain value is zero.
In sums we may exchange the corner being averaged, for example
$\mathbb E\sum_{i,j} a(x^i,i,j)=\mathbb E\sum_{i,j}a(x,i,j)$.
We do **not** use such an exchange inside a Euclidean norm. We use
the triangle inequality on disjoint or overlapping cases and can
overcount squares by any bounded factor. We bound the $L^2$ norm over the
matching and $x$ of the mean Euclidean norm over $H$. Thus in
every use of Jensen below it suffices to bound the expected sum
of squares, by moving just $\mathbb E_H$ through the square root.

### The term from the unweighted circulation

First multiply $dW_H$ by the minimum $\lambda_*$ on the square.
If its circulation is nonzero, at least one edge at $x$ is
active. If just two edges are active, antisymmetry gives zero,
so at least three are active. Two consecutive active edges admit
distinct sampled labels changing on the two edges, respectively,
unless both are the same single projected change. In the latter
case they cancel and the remaining two steps also cancel.

If both edges at $x$ are active, choose such distinct labels.
With both edges good the sum of the norms in expectation over $H$
is bounded by $O(p^2 K(x)^2)$ by summing the products of square
roots of multiplicities. With one bad use
$O(\lambda(x)p^2 B(x)K(x))$, and with both bad use
$O(\lambda(x)p B(x))$ by counting the incident bad active edges.
Each has bounded second norm by (2) and
$p\lambda B=O(1+V)$ from (5).

Otherwise take $xy$ active and $xv$ inactive. Both $yz,zv$
are active.

* If $xy$ is bad, use the distinct changes on $xy,yz$. When
  $yz$ is good, summing at each fixed $i$ over changed labels of
  $xy$ and over good labels at $y$ costs at most
  $O(\lambda(x)p^2\sum_{i\text{ bad}}d_i(x)K(x^i))$, of
  bounded second norm by the same estimates.
  When $yz$ is bad use Jensen. The expected sum of squares is
  bounded by an absolute multiple of
  $$
     p^2\mathbb E\sum_{i\text{ bad}}
           d_i(x)\lambda(x)\lambda(x^i) B(x^i)
        \le p^2\mathbb E(\lambda B^2)=O(1).                    \tag{13}
  $$
  Indeed discard $\lambda(x)\le1$ and exchange ends, noting
  that $d_i(x)$ and badness are the same at both ends. For the
  last bound, (5) gives $p^2\lambda B^2=O(1+u+V^2)$ since
  $\lambda\le2/(1+u)$, and $\mathbb E u=o(1)$.

* Suppose $xy$ good and $xv$ bad. The projected triangle
  $x,y,z$ has three different patterns, since $v$ agrees with
  $x$. Thus we can use distinct changes on $xy,vz$. When $vz$
  is good the ordered-pair variant of (2) gives
  $O(\lambda(x)p^2\sqrt n)$ per bad $j$ at $x$. This gives a
  bounded second norm by (5) since the number of bad directions
  is at most $T+b$. When $vz$ is bad,
  Jensen bounds the squared cost as in (13), with
  $\mathbf1_{j\text{ bad}}$ instead of $d_j(x)\mathbf1_{j\text{ bad}}$.
  For this estimate replace $B$ on the right of (13) by
  $B+\#\{i:t_i>0\}$ and use (5), since also the latter count is
  bounded by $T+b$.

* Finally suppose both edges at $x$ are good. Unless the change
  on $xv$ includes a hidden change owned by one of the points
  of pair $i$, the errors on all the points of pairs $i,j$
  at $y,v$ are identical. Here $xy$ has no hidden changes and
  $xv$ cannot change the errors of its own moving points.
  On the two edges leading to $z$, every moving error change
  would then also be counted as a nonmoving error change on
  the other edge. Adding their bounds $d+u\le1+t$ gives
  $D_F(y,z)+D_F(v,z)\le2$. But $y,v$ differ in one projected
  label and $z$ has a third pattern, requiring a sum at least
  three. Thus the hidden change on $xv$ is necessary. For
  each such label its owner specifies $i$ uniquely. The
  probability of sampling the label on $xy$ is at most $p$.
  Summing the square roots of the multiplicities in the hidden
  version of (2) gives $O(p\sqrt n)$.

### Terms from variation of the cutoff

It remains to account for the extra terms of the four edges,
each with coefficient its endpoint minimum minus $\lambda_*$.
Write $G_+(x)^2=\sum_i (\lambda(x^i)-\lambda(x))_+^2$. There is
a deterministic bound
$$
                        G_+(x)^2\le C_6.                         \tag{14}
$$
Indeed if $a_i(x)$ denotes the untruncated moving error count,
then $U(x)-U(x^i)\le1+2a_i(x)$. The nonmoving errors can decrease
by at most $1+t_i$ and $t_i\le a_i(x)+a_i(x^i)$, so the incoming
terms cancel. Divide by $\max(L,U(x))$ for the increase of
$\lambda$ and use $\sum_i a_i(x)=U(x)$. In addition
$$
     \sum_{i\text{ bad}}|\lambda(x)-\lambda(x^i)|
                     =O(1+V)                               \tag{15}
$$
by summing separately for increases and decreases. Increases
are at most $(1+2a_i(x))/\max(L,U(x))$ as in (14). Decreases
are at most $\lambda(x)\min(1,(1+2(e_i(x)+e_i(x^i)))/L)$ as
in (6). Sum only on bad directions, of number at most $T+b$,
and use $\lambda\le2/(1+u)$. On **every** good edge
the cutoff varies by at most $1/L$. On an active good edge the
cutoff is constant by (1).

For a bad edge the expected sum of squares of its extra terms,
summed over all squares and averaged over base points, is
$O(\mathbb E p B G^2)=O(1)$. Indeed take the endpoint adjacent
to the minimum, as in proving (8), and bound the probability
of activation by $p d_i$. This is an estimate after squaring,
so we may count at the assigned endpoint. Use (5),(6) and
$\lambda\le2/(1+u)$.

For clarity, any terms with coefficients $O(1/L)$ on active
good edges at $x$ give a bounded
second norm after averaging over $H$. Each edge appears
at most $n$ times, and the mean norm of the good activation
indicators at $x$ is at most $pK(x)$. This also applies to a
bound by $O(1/L)$ whenever there is an incident active edge
of either kind, by (3) applied to activation indicators, whose
norm satisfies the same bound. Indeed $\sqrt{pB}$ has bounded
second norm by (1). We handle the remaining terms
as follows.

* Consider an active good edge $xy$ at $x$. If the minimum is
  at $v$ use the product of $G(x)$ and the norm of good
  activation indicators at $x$. After averaging over $H$
  it has bounded second norm by (2),(6).
  If the minimum is at $z$, the coefficient is
  $\lambda(y)-\lambda(z)$. When $vz$ is good, bound this by
  $(\lambda(x)-\lambda(v))_++1/L$, already covered. When $vz$
  is bad use Jensen and sum the squares at $z$, where the
  bound is $O(p\#\{i:t_i(z)>0\}G_+(z)^2)$ after averaging over
  the sample. Indeed $xy$ has one label to be sampled, $vz$
  specifies the bad direction, and the perpendicular direction
  supplies the squared cutoff increase. Use (14) and (1).

* Consider an active good edge $yz$ away from $x$, so
  $\lambda(y)=\lambda(z)$. A positive extra coefficient means
  the minimum is at $x$ or $v$. If at $v$ and $xv$ bad, use
  the preceding Jensen estimate at $v$ with bad direction $vx$
  and increase toward $z$. Otherwise the coefficient is at most
  $$
           |\lambda(y)-\lambda(x)|+1/L.
  $$
  When $xy$ is bad, the absolute difference costs at most
  $O(\sum_{i\text{ bad}}|\lambda(x^i)-\lambda(x)|p K(x^i))$
  in mean over $H$, by summing first over $i$. This has bounded
  second norm by (2), (5), and (15). Otherwise the absolute
  difference is at most $1/L$.

For the last $O(1/L)$ terms away from $x$ there is just one
additional case to check, when neither edge incident to $x$
is active. In this case the two opposite edges are both active
if either is. If both are good, their coefficients are identical
and the terms cancel. Otherwise the opposite bad edge is active.
For terms on $yz$ of size $O(1/L)$ when $vz$ is active and bad,
Jensen bounds the expected sum of squares by
$O(n p\mathbb E B/L^2)$, counting at $v$. This is bounded.
The same proof works with the two directions exchanged and
completes (12).

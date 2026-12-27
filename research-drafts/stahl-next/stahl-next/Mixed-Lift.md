# Integrating products from disjoint lists of labels

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

We work in the [free-slice setting](Free-Squares.md#setting-and-notation)
with $n\to\infty$, $M=O(\sqrt n)$ further labels, and total
designated error $Q=o(\sqrt n)$. The matching and its uniform
transversal are averaged by $\mathbb E$. The random sample $H$
is averaged separately. Write $x^i$ for flipping the $i$-th
matched pair and $-x$ for the complementary transversal.

For any array $a_H(x)$ of scalars indexed by directions or squares
put
$$
   \mathcal N(a)=\left(\mathbb E
                   (\mathbb E_H |a_H(x)|_2)^2\right)^{1/2}.
$$
In particular the sampling mean is **inside** the second norm.
For a circulation $c$ let an assignment of cost $\delta$ mean
that it is split into four real contributions, one at each corner
of its square, whose Euclidean norm over squares assigned at a
corner has mean at most $\delta$ over all choices. The orientation
of each square is common to its four contributions. The assigned
costs add by the triangle inequality.

## The potential and its integer values

Let $a$ be a bounded antisymmetric integer cochain on the projected
patterns as in [the free-square estimates](Free-Squares.md).
Write $a'$ for its cutoff by the smaller of the two endpoint
values of $\lambda$. There is a real potential $P$ depending on
the matching and this sample such that, with
$\delta_i P=P(x^i)-P(x)$,
$$
 \mathcal N(P)=O(1),\qquad
 \mathcal N(a)=O(1),\qquad
 \mathcal N(\delta P-a)=o(1),\qquad
 \mathbb E\mathbb E_H\operatorname{dist}(P,\mathbb Z)=o(1).       \tag{1}
$$
We can take the same potential at $-x$ for the same cochain
evaluated on complementary transversals.

First $\mathcal N(a)=O(1)$ and $\mathcal N(a-a')=o(1)$ by
[the good and bad edge estimates](Free-Squares.md#good-and-bad-edges).
Indeed on bad edges the squared conditional mean norm is
$O(pB)$, of mean $o(1)$. The good edges have bounded conditional
mean norm outside the exponentially small exception. On all of
them the cutoff differs from one by at most
$1-\lambda(x)+1/\sqrt n$, with mean $o(1)$. Here $p=O(1/\sqrt n)$
is the sampling bound.

Take $D_i=(I-\mathrm{flip}_i)/2$, $\mathcal L=\sum_i D_i$ and
$P=-\mathcal L^{-1}\sum_i D_i a'_i/2$, with inverse zero on
constants. Its norm bound follows by (11) of
[the cofill](Free-Squares.md#a-directional-cofill-with-two-norms).
To see why we get a small error **in the full difference**, put
$A_{ij}=D_i a'_j-D_j a'_i$. Then
$$
       a'_j-\delta_j P=\sum_i D_i\mathcal L^{-1} A_{ij}.
$$
By the [natural corner bound](Free-Squares.md#a-bound-at-the-natural-corners)
we have $\mathcal N(A)=O(1)$. By (8) and the representation
preceding (11) there is a matrix $C$ such that
$A_{ij}=D_iD_j C_{ij}$ and $\mathcal N(C)=o(1)$.

Split the noise integral for the inverse at $1-\tau$, with
$0<\tau<1/2$. On $1-\tau<q<1$ use $A$ itself. The conditional
Bessel bound in (11) gives
$$
      \mathcal N\left(\int_{1-\tau}^1
             \sum_i D_i Q_q A_{i\bullet}\,\frac{dq}q\right)
      \le \mathcal N(A)\int_{1-\tau}^1\frac{dq}{\sqrt{1-q^2}}
      =O(\sqrt\tau).
$$
On the remaining interval apply that bound twice at $\sqrt q$,
first summing in $i$, then applying $D_j Q_{\sqrt q}$ to entry
$j$. The second operation is the same bound on a diagonal
matrix. Since $D_i^2=D_i$, this gives a cost at most
$\mathcal N(C)\int_0^{1-\tau} dq/(1-q)=o_\tau(1)$.
First let $n$ tend to infinity and then $\tau$ to zero.
This proves the difference assertion.

Finally $\exp(2\pi\mathrm i P)$ has gradient of mean norm $o(1)$
because $a$ is integer. The [mean-zero cube inequality](Cube-Winding.md#a-cube-estimate-for-forms)
applied after subtracting its mean on each cube puts this phase
within $o(1)$ in mean of a constant unit phase on each matching
and sample, on average. Indeed project the mean to the circle,
at most doubling the error. Subtract a suitable constant in
$[-1/2,1/2]$ from $P$. This preserves the other bounds and proves
(1) by the chord estimate on the circle.

## A mixed area formula

Take two such cochains $a,b$ from **independent** samples. Either
can be read on the complementary sheet, meaning that we use
$-x,-x^i$ everywhere for that cochain and its cutoff. For
a square with cyclically oriented edges $e=0,1,2,3$ put
$$
         \mathcal A(a,b)=\tfrac14\sum_e a_e(b_{e+1}-b_{e-1})
                                                                  \tag{2}
$$
with subscripts modulo four. Write $P$ for the potential in (1)
for $a$, and set
$$
                  w(x,y)=\tfrac12(P(x)+P(y))\,b'(x,y).
$$
Then

1. $dw-\mathcal A(a,b)$ has an assignment of cost $o(1)$, where
   $dw$ is the circulation around the square.
2. The following edge phase error has mean Euclidean norm $o(1)$
   over directions at a vertex.
   $$
             \operatorname{dist}\big(2w_i(x)-a_i(x)b_i(x),2\mathbb Z\big).
                                                                  \tag{3}
   $$

We give the details since small first moments alone would be
insufficient to multiply the errors. Two quantities from the
independent samples evaluated at the **same** corner satisfy
$$
           \mathbb E\mathbb E_H |U(x)|_2 |V(x)|_2
                      \le\mathcal N(U)\mathcal N(V).             \tag{4}
$$
Here $H$ now denotes both samples together. Condition first on
the matching and the corner, then apply Cauchy–Schwarz.

For the first claim let $\bar P$ be the mean over the four
vertices. Direct expansion gives
$$
           dw=\bar P\, db'+\mathcal A(\delta P,b').
$$
Indeed the midpoint average on edge $e$ minus $\bar P$ is
$(\delta_{e-1}P-\delta_{e+1}P)/4$ with increments oriented
around the boundary. Replacing the last area by $\mathcal A(a,b)$
costs $o(1)$ by (4), since each product uses adjacent edges and
can be assigned to their common corner. Use (1) for the first
replacement and $\mathcal N(b-b')=o(1)$ for the second.

To handle $\bar P\, db'$, split $db'$ into the contributions
of (8) in [the cutoff calculation](Free-Squares.md#cutting-off-the-edge-field).
First cancel opposite signs among the four contributions on each
square, decreasing absolute values until all have the same sign.
Then the absolute sum is $|db'|$. At each contributing corner
$v$ replace $\bar P$ by $P(v)$. This part has cost $o(1)$ by
(4), the bound on $P$ and the small second norm of the assigned
contributions. The error per square can be bounded without
taking any maximum over a neighborhood in (4). In fact
$$
 |\bar P-P(v)|\le C+\sum_{e\text{ on square}}|\delta_eP-a_e|
$$
by traversing the square, since $a$ is bounded. The constant
part is paid by (8). For each edge $e$ assign its error term
times $|db'|$ to one endpoint of $e$, bounding the Euclidean
norm there by the product of the incident edge error norm and
the natural square norm, up to an absolute constant. Use (4) with
$\mathcal N(\delta P-a)=o(1)$ and $\mathcal N(db')=O(1)$.
Such upper bounds on absolute values suffice for assignments,
by splitting a signed quantity in proportion to its bounds.

For (3) write
$$
          2w_i=2P(x)b'_i+(\delta_iP)b'_i.
$$
In the first term replace $b'$ by $b$ and then $P(x)$ by its
nearest integer. The first replacement costs $o(1)$ by (4).
The second uses (4) again, since the bounded distance to the
integers has $\mathcal N=o(1)$ by (1). The result is even.
In the last product replace $\delta P$ by $a$ and $b'$ by $b$,
as in the area estimate. This proves the claimed edge bound.

# Opposite signs of the matching degree

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Winding determinants](Tree-Radius-Orders.md#a-finite-determinant-formula) ·
[Degree on a fixed matching](Tree-Matching-Degree.md#the-obstruction)

## Six pairs suffice

In the signed convention of (2) of the
[radius order formula](Tree-Radius-Orders.md#a-finite-determinant-formula)
the following three words give the indicated integers.
The word records the matched pairs in order of decreasing
point radius.

| Word | Degree |
|---|---:|
| 001122334455 | $-12\,023\,808$ |
| 012345012345 | $504\,192$ |
| 012345543210 | $-43\,008$ |

Thus even the signs of the contributions to the global
degree need not agree. Through five pairs all degrees
at a fixed size have the same sign. The calculation below
removes all directed tail choices from the formula.

## Summing the tails

Let $k=m-1$ for $m$ pairs. Number the pairs from $0$ to $k$
with point one in pair zero. As in (1) of the winding
determinants, use rows $e_1,\ldots,e_k$ of the identity
matrix and $e_0=0$. Order the arrows by their head labels,
i.e. by the points chosen in their heads, in decreasing
radius order.

Fix the resulting $k$-term sequence of head **pairs**
$h_1,\ldots,h_k$. Put $H_i=e_{h_i}$, and let $X_i=e_{x_i}$
for a sequence of tail pairs. Then the two matrices in the
winding formula are $H-X$ and $H+B X$, where
$$
 B_{ij}=\begin{cases}
      2(k-i+1)&j=i,\\
      2&j<i,\\
      0&j>i .
 \end{cases}
$$
We may sum over all tails, since the first determinant
excludes every choice that fails to give a tree.

With $o_a=\#\{i:x_i=a\}$ define
$$
 L(h)=\sum_x \det(H-X)\det(H+B X)\prod_a o_a!.
$$
Form the matrices
$$
     Z_{ij}=[h_i=h_j]-(2k+1)[h_i=0],\qquad J_{ij}=1 .
$$
Use just two polynomial determinants
$$
 P(t)=\det(Z+t B^\top),\qquad
 Q(t)=\det(Z+J+t B^\top)-P(t).
$$
Then
$$
 L(h)=(2k)!\sum_{s=0}^k (-1)^s s!\,[t^s]\left(
          \frac{P(t)}{(k+s+1)!}+\frac{2k Q(t)}{(k+s+2)!}
                                               \right).           \tag{1}
$$

To recover the signed degree, sum (1) over multisets of
$k$ point labels from the radius-ordered list, using the
corresponding head pairs. Multiply each term by
$\prod_p (2s_p-1)!!/s_p!$ where $s_p$ is the multiplicity
of label $p$. Indeed we temporarily ordered all arrows with
the same label. Their tails are distinct in any tree and
the summand is unchanged by their permutation, by the
[tie calculation](Tree-Radius-Orders.md#the-phase-winding).

## Proof by simplex integration

For a probability vector $u=(u_0,\ldots,u_k)$ in the open
simplex, draw the tails independently with law $u$.
Write $a=(u_1,\ldots,u_k)$ as a row. Then
$X_i=a+Y_i$ where the independent rows $Y_i$ have mean zero
and covariance
$$
 \Sigma=\operatorname{diag}(a)-a^\top a,\qquad
 \det\Sigma=\prod_{b=0}^k u_b .
$$
The simplex integral of $\prod_b u_b^{o_b}$ in the coordinates
$u_1,\ldots,u_k$ equals $\prod_b o_b!/(2k)!$. Thus $L(h)$ is
$(2k)!$ times the integral of the expected determinant product.

Put $U_i=H_i-a$ and $V_i=H_i+2k a$, using the row sums of $B$.
The expected product satisfies
$$
 \begin{aligned}
 \mathbb E\det(U-Y)\det(V+B Y)
      =\det\Sigma\sum_{s=0}^k (-1)^s s!\,
                   [t^s]\det(U\Sigma^{-1}V^\top+t B^\top).        \tag{2}
 \end{aligned}
$$
To see this, whiten all rows by right multiplication by
$\Sigma^{-1/2}$. Expand the first determinant using random
rows at $S$, with $|S|=s$. In the second determinant choose
the rows $T$ supplied by $B Y$. Only the same set $S$ of
independent random rows can survive, by multilinearity,
alternation and centering. Their ordered coefficient in
the second determinant is $\det B_{T,S}$. The expected
product of the two minors of these random rows is zero
unless their column sets coincide, and is $s!$ when they do,
by expanding both determinants and using identity covariance.
Summing over those columns gives the complementary minor
of $U\Sigma^{-1} V^\top$ by Cauchy–Binet. The Laplace sign
is $(-1)^{\sum S+\sum T}$, exactly as in the coefficient
of $t^s$ on the right. Undoing whitening proves (2).

The inverse covariance is
$\operatorname{diag}(1/u_1,\ldots,1/u_k)+J/u_0$.
Consequently
$$
                (U\Sigma^{-1}V^\top)_{ij}
                       = Z_{ij}/u_{h_i}+2k.
$$
In a term with $s$ rows from $B^\top$, at most one of the
remaining rows can be from the constant matrix $2k J$.
All rows taken from $Z$ must have distinct head pairs,
since duplicate rows give determinant zero. Thus a product
of $r$ reciprocal factors cancels exactly $r$ distinct
factors of $\det\Sigma$. Its remaining simplex integral
is $1/(2k+1-r)!$ by the same monomial integral. With no
constant row we have $r=k-s$. With one such row we have
$r=k-s-1$. These two cases give $P$ and $2kQ$ in (1),
respectively.

## Replay

Run `leancap-run python3 -B tree_radius_signs.py`.
The [integer check](tree_radius_signs.py) compares (1)
with direct summation for every head sequence through
four pairs, checks all matchings through five pairs,
then checks the three six-pair words.

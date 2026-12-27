# A path identity for the residual at arbitrary biases

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Residual on faces](Residual-Faces.md#two-bounds-for-product-means) · [Sharp biased loss](Biased-Faces.md#an-obstruction-for-arbitrary-laws-near-one-corner)

## Coupling two samples

Use the [pointwise separation notation](Residual-Potentials.md#pointwise-separation-without-consistent-assignments).
Fix an arbitrary matching and any bias vector $z\in[-1,1]^n$.
Write $a_i=|z_i|$, $p_i=(1-a_i)/2$, $b=\sum_i(1-a_i)$.
Choose a nearest corner $x_0$ with either tie rule.

From $x_0$ form two corners $X,Y$ by switching disjoint
sets of coordinates. Independently at each $i$, switch
only in $X$, switch only in $Y$, or switch in neither,
with probabilities $p_i,p_i,a_i$. Each corner has the
product law of mean $z$. Write $J$ for the set switched
on one side. Join $X$ to $-Y$ in the cube by switching
the coordinates off $J$ in uniform random order.
On this path sum the signed unpaid vectors, each evaluated
at the departure end of its step, and call the result $R$.
Thus the corresponding sum of all changes, paid and unpaid,
is $(f(X)+f(Y))/2$.

For $z_J$ equal to $x_0$ off $J$ and zero on $J$,
$$
                \mathbb E[R\mid J]=\widehat u(z_J),
        \qquad \mathbb E R=\widehat u(z).                     \tag{1}
$$
Moreover, for every $q\ge2$,
$$
 \left\|\left(\Delta-
       \mathbb E[\langle f(X),R\rangle\mid X,J]\right)_+
                           \right\|_{L^q(X,J)}
                   \ll \sqrt q\,\|\sqrt{|J|}\|_q .            \tag{2}
$$
In particular
$$
    \|\widehat u(z)\|_1\ge \Delta-C\sqrt b
       - \mathbb E\langle f(X)-\widehat f(z),R\rangle .         \tag{3}
$$
The constants are absolute. In the last term one may
replace $f(X)$ by $(f(X)+f(Y))/2$. Thus this version of
the separation problem only needs a bound on a signed
covariance with the **unpaid** part. Using arbitrary
predictions for the full palette encounters the
[biased example](Biased-Faces.md).

## The integral and the path

To prove (1), assign the moving coordinates independent
clocks uniform on $[-1,1]$ and process them in decreasing
order. Conditional on $J$ and the clock $v$ of a moving
coordinate $i$, the other moving coordinates have means
$v(x_0)_j$ at its departure, independently. Those in
$J$ have independent fair signs throughout. Since $r_i$
is odd under flipping $i$, its resulting mean is
$\widehat r_i(v z_J)/v$ for $v\ne0$. This quotient is
even in $v$ by the complement rule. For $i\in J$ the
same expression vanishes. Hence the sum of the integrals
equals $\widehat u(z_J)$ by the
[noise integral](Residual-Potentials.md#pointwise-separation-without-consistent-assignments)
applied to the unpaid vectors. Now $z_J$ has independent
entries with means $z_i$, giving (1).

Pointwise, since the path pays at most $2s(n-|J|)$,
$$
    \langle f(X),R\rangle
      \ge N-D(f(X),f(Y))-2s(n-|J|)
      =\Delta-\big(D(f(X),f(Y))-2s|J|\big),                   \tag{4}
$$
where $D$ is Hamming distance. Given $J$, the two
configurations are uniform opposite transversals on the
$|J|$ moving pairs of the comparison $X,Y$. The positive
part of the parenthesis in (4) therefore has conditional
$q$-norm $O(\sqrt{q|J|})$, by the path estimate below.
This gives (2). Taking expectations directly using
$\mathbb E\sqrt{|J|}\le\sqrt b$ and using (1) proves
(3). Reversal followed by complementation preserves the
law of the path, with endpoints $Y,-X$, and preserves
its sum $R$. This proves the symmetric version.

## A tail bound with prescribed pairs

For any $r$ fixed pairs, freeze the other choices. Let $U$
be a uniform transversal and $V$ its opposite on these pairs.
For every $q\ge2$,
$$
           \|(D(f(U),f(V))-2sr)_+\|_q\ll\sqrt{qr}.             \tag{5}
$$
Indeed, apply the
[fixed-pair path](Local-Transfers.md#a-path-bound-with-fixed-pairs)
to the parity of the palette. Conditional on $U$ the expected
cost at step $j$ of its coupling, for $2\le j\le r-1$, is
the mean over a row of the absolute difference of the two
color proportions on groups of sizes $j-1,r-j$. After also
averaging $U$, conditional on the row the smaller group is
a uniform sample. The absolute difference is at most twice
the deviation of its color proportion from the total row
proportion. The hypergeometric tail bound gives $q$-norm
at most $C\sqrt{q/\min(j-1,r-j)}$. Conditional Jensen
preserves this bound for the conditional mean given $U$.
Sum over $j$ by Minkowski and allow one each for the first
and last steps, with $r\le1$ immediate. Every path costs at
least the positive part in (5), proving the estimate.

For example fix a face, and fix arbitrary magnitudes $a_i$
on its free coordinates. Keep the prescribed signs off the
face and take **random independent orientations** on the
free coordinates to form $z$. Then
$$
 \| (\Delta-\|\widehat u(z)\|_1)_+\|_{L^q(\mathrm{orientations})}
       \ll\sqrt q\,\|\sqrt{|J|}\|_q
       \ll \sqrt{qb}+q.                                      \tag{6}
$$
To see this, draw $X$ from the product law of mean $z$.
Predict by $f(x_0)$ in the
[proof on faces](Residual-Faces.md#two-bounds-for-product-means).
Thus the shortfall is bounded by twice the conditional mean
positive excess of $D(f(x_0),f(X))$ over $2s$ times the
number of switches. Given the switched set, $x_0,X$ are
uniform opposite there, so (5) and Jensen apply. The
switched set is dominated by $J$ and the final estimate
uses the usual Bernstein tail of a sum of independent
indicators of total mean $b$. In particular this bound
can be used simultaneously on any predetermined finite
list of magnitudes with $q$ of order the logarithm of
the list size plus two. It does not assert uniform
separation over all orientations.

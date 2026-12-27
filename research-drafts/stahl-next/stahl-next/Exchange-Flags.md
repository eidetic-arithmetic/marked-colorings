# One exchange matrix for both ends and every degree

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The two sampling laws

Color the $m$-sets of $2m$ points antipodally, $m\ge2$. At a
uniform set $Y$ write down the entire binary exchange matrix
$$
       A_{ij}=h(Y)+h(Y-i+j)\pmod 2,\qquad i\in Y,\ j\notin Y.
$$
Write $N_i$ for the support of row $i$ and $N'_j$ for the
support of column $j$. We will use two distributions.

* At an independent uniform row and column given $Y$ let
  $U(\epsilon,b,c)$ give the joint probabilities of $A_{ij}=\epsilon$,
  $|N_i|=b$, $|N'_j|=c$.
* At two independent uniform rows $i,k$ **with replacement**
  let $J(b,c,t)$ give the joint probabilities of $|N_i|=b$,
  $|N_k|=c$, $|N_i\cap N_k|=t$.

Both laws are symmetric in $b,c$. For $U$ this uses complementation
of $Y$, which transposes $A$. In particular the columns also
have law $J$. Write $P_b$ for the common degree distribution.
Then
$$
 \sum_c U(1,b,c)=bP_b/m,\qquad
 U(1,b,c)=U(1,m+1-b,m+1-c).                                    \tag{1}
$$
For the latter reverse the oriented edge. The row and column
cliques of size $m+1$ are unchanged as sets, and the reference
color switches. Subtracting $\mathbf1_{b=c=t}P_b/m$ from $J$ and
dividing by $1-1/m$ gives the nonnegative law $J_*$ at distinct
rows.

Here are two scalar constraints which use the same distance-two
disagreement probability $p_2$ of the original coloring.
$$
 \begin{aligned}
 1-2p_2
   &=\sum_{\epsilon,b,c} U(\epsilon,b,c)
       \left(1-\frac{2(b-\epsilon)}{m-1}\right)
       \left(1-\frac{2(c-\epsilon)}{m-1}\right),\\
 p_2&=\sum_{b,c,t} J_*(b,c,t)
           \frac{(m-1)(b+c)-2bc+2t}{m(m-1)}.                  \tag{2}
 \end{aligned}
$$
For the first, compare entries $(i,l),(k,j)$ at a random
corner $(i,j)$, with $k\ne i,l\ne j$ independent. Their signs
are conditionally independent given the corner bit and the two
degrees, with the displayed means. For the second compare
$(i,j),(k,l)$ for uniform distinct rows and distinct columns.
There are $b(m-c)-(b-t)$ ordered choices with first bit one
and second zero, and the reverse count interchanges $b,c$.
In either experiment the corresponding neighbors of $Y$ are
uniform at distance two.

The two laws also agree separately at each **fixed** $b$ and
each bit $\epsilon$:
$$
 \sum_c U(\epsilon,b,c)\frac{c-\epsilon}{m-1}
   = \sum_{c,t} J_*(b,c,t)\,
        \frac{\epsilon t+(1-\epsilon)(c-t)}m.                   \tag{3}
$$
Both sides give the probability that the first row has degree
$b$, the chosen entry is $\epsilon$, and a random other entry
in the same column is one. In particular, expanding the first
identity in (2) and using (3) recovers the second.

## Passing to smaller grounds

Choose $s$ rows and $s$ columns uniformly and independently,
$2\le s\le m$. On the resulting $2s$ points use all $s$-sets,
keeping the unselected points of $Y$ fixed. This is a uniform
restriction with a uniform vertex. Its exchange matrix at that
vertex is exactly the sampled submatrix. Hence **both** of the
following projections must agree with statistics of the same
law on colorings of $J(2s,s)$.

1. At a uniform corner keep the bit $\epsilon$. The two
   degrees have the laws of $\epsilon$ plus independent
   hypergeometric counts with population $m-1$, success counts
   $b-\epsilon,c-\epsilon$ respectively and sample size $s-1$,
   mixed according to $U$.
2. For two distinct sampled rows draw $s$ columns without
   replacement from the four categories of sizes
   $t,b-t,c-t,m-b-c+t$, mixed according to $J_*$. This gives
   the entire two-row law, up to column permutation.

The counting proof conditions on the chosen corner or ordered
pair of rows first. No antipodality on the smaller ground is
assumed. In the second test $J_*$ has another description.
Choose an $(m-2)$-set and color all pairs of the remaining $m+2$
points by the corresponding extensions. At a uniform edge of
this complete graph compare both endpoint neighborhoods with
the edge color, omitting the endpoints. The two degrees and
overlap have precisely law $J_*$. Indeed the two endpoints
are exactly the two deleted points at $Y$.

## Coupling the two orientations

Suppose there is no one-change geodesic to a complement and use
the [centered functions, kernels and matrices](Harmonic-Rows.md#two-pools)
$u,Z_e,M_{de}$ and the [exchange moments](Harmonic-Rows.md#the-exchange-matrix)
$V^d_e$. The following is a joint strengthening of the exchange
matrix test there. All of its auxiliary diagonal blocks are fixed
by the single law $J$. For $d\in\{0,1\}$ and $0\le e\le m/2$ set
$$
 \begin{split}
 H^0_e[b,c]&=\sum_t J(b,c,t)\, Z_e(b,c;t),\\
 H^1_e&=\operatorname{diag}(P_b)-H^0_e,\qquad
 R^d_e=(m-1)^{d/2}V^d_e .
 \end{split}                                                   \tag{4}
$$
Use only $e\le b,c\le m-e$. For $d,e\in\{0,1\}$ also set
$$
 \begin{aligned}
 \rho_0(\epsilon,b)&=1,&
 \rho_1(\epsilon,b)&=\frac{m\epsilon-b}{\sqrt{b(m-b)}},\\
 T_{de}[b,c]&=\sum_\epsilon U(\epsilon,b,c)
                     \rho_e(\epsilon,b)\rho_d(\epsilon,c).
 \end{aligned}                                                 \tag{5}
$$
Here $b$ ranges from $e$ to $m-e$ and $c$ from $d$ to $m-d$,
so the denominators are nonzero.

**Theorem.** For every $d,e$ in (4),
$$
             \begin{pmatrix}
              M_{de}&R^d_e\\ (R^d_e)^\top&H^d_e
             \end{pmatrix}\succeq0 .
$$
When both degrees are at most one, require the larger matrix
$$
 \begin{pmatrix}
  M_{de} & R^d_e & R^e_d\\
  (R^d_e)^\top&H^d_e&T_{de}\\
  (R^e_d)^\top&T_{de}^\top&H^e_d
 \end{pmatrix}\succeq0 .                                      \tag{6}
$$
Moreover the $(1,p)$ column in (6), the parity sign at distance
one, is the linear combination of the middle group of columns
with coefficients
$$
      \beta_b^0=1-2b/m,\qquad
      \beta_b^1=-2\sqrt{b(m-b)}/m                             \tag{7}
$$
using superscript $e$. The same holds for the last group with
superscript $d$.


For the proof abbreviate $w_i^d=v_d(\{i\})$ for $d=0,1$. In
the same space as the coefficient vectors $U_{r,u}^{de}(Y)$
from the two-pool expansion, form the row vectors
$$
  F_b^{de}=\frac{(m-1)^{d/2}}m
       \sum_{i:\,|N_i|=b}w_i^d\otimes v_e(N_i).
$$
For $e\le1$ form the column vectors
$$
  \widetilde F_c^{de}=\frac{(m-1)^{e/2}}m
       \sum_{j:\,|N'_j|=c}v_d(N'_j)\otimes w_j^e.
$$
All matrix entries below are inner products averaged over $Y$.

The block between the original coefficient vectors and $F$
is $R^d_e$ by the definition of $V^d_e$, and that for
$\widetilde F$ follows by complementation, which interchanges
the pools. The Gram matrix for $F$ at $d=0$ is the first line
of (4) by the kernel formula. Since
$1+(m-1)\langle w_i^1,w_k^1\rangle=m\mathbf1_{i=k}$, its Gram
matrix for $d=1$ is the indicated difference. The same applies
to $\widetilde F$ with the degrees interchanged. For the mixed
inner products use
$$
      (m-1)^{e/2}\langle v_e(N_i),w_j^e\rangle
                   =\rho_e(A_{ij},|N_i|)
$$
and its transpose. This proves (5) and (6).

Finally the function $j\mapsto 1-2A_{ij}$ on singletons has
constant term $\beta_b^0$ and degree-one coefficient vector
$\beta_b^1 v_1(N_i)$ when $|N_i|=b$. Indeed its centered
part is $-2(A_{ij}-b/m)$, so the formula follows from the
same identity for $\rho_1$, dropping the degree-one term at
$b=0,m$. Expanding next in the singleton $i$ gives
$U_{1,p}^{de}=\sum_b\beta_b^e F_b^{de}$, proving (7).
The other expansion uses columns first.

Thus the two orientations share all columns of the centered
row, and the degrees share all intersection numbers of pairs
of exchange neighborhoods. For example, a null vector of one
diagonal block of (6) must also vanish against the other
orientation. Estimating the two sets of exchange moments
separately loses that restriction. The tests are necessary
conditions. Realizability by a global coloring remains an
additional requirement.

# A square-root bound on a matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Put $m=k+1$. Fix a perfect matching of $2k+2$ points, $k\ge2$, and
keep just the $k$-sets choosing at most one point of each pair, with
disjointness for adjacency. There is an absolute $C$ such that
for all positive integers $d$ with
$$
                         2d+1>C\sqrt m
$$
and all nonnegative integer point weights of sum $W$, the price of
$d+e(S)$ is at least $W+2d+2$. For $d\le k$ this is exact also on
the full ground, by the usual Kneser upper bound and added stars.

The constant here is large. The [random face bound](face-centering.md#theorem)
and [two-step bound](paired-steps.md#theorem) give explicit alternatives.
The improvement in the exponent comes from balancing transitions
on the graph of sign changes, followed by a separate argument for
signs with little Fourier mass at high degrees.

## Tests for one sign

Use uniform expectations on $\{-1,1\}^m$. Put
$$
 T_i f(x)=\tfrac12(f(x)+f(x^i)),\qquad
 \partial_i f(x)=\tfrac12 x_i(f(x)-f(x^i)),\qquad
 I(f)=\sum_i\mathbb E|\partial_i f|
$$
where $x^i$ flips bit $i$. Write $W_j(f)$ for the squared norm at
Walsh degree $j$, $P_{\le D}$ for orthogonal projection onto degrees
at most $D$, $\mathcal L=\sum_i(1-T_i)$ for the multiplier $j$, and
$Q_q$ for the multiplier $q^j$.

We prove that for any sign $h$ there are real tests $V_i$ independent
of bit $i$ with
$$
 \begin{gathered}
 \mathbb E V_i=0,\qquad V_i\in[0,\partial_i h]
          \quad\text{(the interval with these two endpoints)},\\
 \sum_i\mathbb E|V_i-\partial_i h|\le C\sqrt m,\qquad
 \sum_i\mathbb E[V_i\partial_i f]\le I(f)-1
                          \quad\text{for every odd sign }f.       \tag{1}
 \end{gathered}
$$
Here odd means $f(-x)=-f(x)$.

To deduce the theorem, use the [signs of the names](matching-cube.md#from-a-coloring-to-signs).
Equalize the weights in each pair by adding stars at the lighter
point and increasing the budget correspondingly. Pad with unused
colors if necessary. The new total weight $W'$ is even and each
full choice from the pairs has weight $W'/2$. If the original
price were at most $W+2d+1$, the $W'+2d+1$ names would give odd signs
$f_c$ of odd-integer-valued sum $H$ with
$$
 J(H)+\sum_c(I(f_c)-1)\le m-2d-1,
 \qquad J(H)=\sum_i\|T_i H\|_1.
$$
Use (1) for $h=\operatorname{sgn} H$. On a change of $h$, the
derivative of $H$ has the same sign and at least unit magnitude.
Else $V_i=0$ and $|T_i H|\ge1$. Hence
$$
 J(H)+\sum_c(I(f_c)-1)
  \ge J(H)+\sum_i\mathbb E[V_i\partial_i H]
  \ge m-\sum_i\mathbb E|V_i-\partial_i h|.
$$
This gives the claimed bound. It remains to construct the tests.

## Balancing the edges

Call an edge of the cube active for a sign if the sign changes.
On the graph of edges active for $h$ choose nonnegative vertex
weights $a_x$ minimizing
$$
                 \sum_x a_x-\sum_{xy}\log(a_x+a_y).
$$
A minimum exists with all edge sums positive, since the linear term
dominates at infinity and a vanishing edge sum sends the objective
to infinity on bounded sets. For each such edge write $D_{xy}=a_x+a_y$
and $p_{xy}=1/D_{xy}$. Put $p_{xy}=0$ on all other pairs. The
one-variable optimality conditions give
$$
           \sum_y p_{xy}\le1,\qquad
           \sum_y p_{xy}=1\quad\text{if }a_x>0.                  \tag{2}
$$

Fix constants $L\ge1$, a positive integer $D$ and $\epsilon>0$,
to be chosen independently of $m,h$. On every edge $xy$ active
for $h$ put
$$
  \lambda_{xy}=\min\{1,L/\sqrt m+L\sqrt m/D_{xy}\}.
$$
Start with $V_i=(1-\lambda_{xy})\partial_i h$ there, for $y=x^i$,
and zero elsewhere. By (2) the total $L^1$ change from $\partial_i h$
is at most $2L\sqrt m$. Center each test by scaling down just the
entries of the sign with greater total magnitude. This costs
$\sum_i |\mathbb E V_i|$ using the tests before centering, at most
$(1+2L)\sqrt m$ since
$\sum_i|\mathbb E\partial_i h|\le\sqrt m$ by Bessel.

Finally discard a test, replacing it by zero, if
$\|P_{\le 2D}V_i\|_2>\epsilon$. This costs $O_{L,D,\epsilon}(\sqrt m)$.
Indeed
$$
      \sum_i\|P_{\le 2D}\partial_i h\|_2^2\le 2D+1,
      \qquad
      \sum_i\|V_i-\partial_i h\|_2^2\le (1+4L)\sqrt m
$$
before discarding, since all changes have magnitude at most one.
These tests meet the first three requirements of (1). They still
satisfy $|V_i|\le 1-\lambda_{xy}$ on edges active for $h$.

## Charging a bounded field

For any sign $f$ write $U_i=\partial_i f$ and put
$$
              B_A(f)=\sum_{i\in A}\mathbb E[|U_i|-V_i U_i].
$$
Here $A$ will contain all directions or omit just one. We claim that
for any field $g_i$ independent of bit $i$ with $|g_i|\le1$ and
$\sum_i |g_i(x)|^2\le K^2$ pointwise, if $L\ge10K$ then
$$
             \sum_{i\in A}\mathbb E|g_i U_i|\le 8 B_A(f).         \tag{3}
$$

Count undirected edges active for $f$ in directions in $A$, omitting
the same normalization $2^{1-m}$ from both sums. Call the cost of
such an edge $1-V_i U_i$. The case $L\ge\sqrt m$ is immediate
since all costs are one. Otherwise all costs are at least $L/\sqrt m$.
Call a counted edge aligned if both endpoints agree between $f$
and $h$. Every other counted edge has cost at least one.

Write $k_x$ for the degree active for $f$ in all directions and $s_x$
for the number of counted edges at $x$. First consider aligned edges
$xy$ in direction $i$ with $D_{xy}\ge4(k_x+k_y)$. Send a unit from
each to parallel edges $x^j y^j$ in proportions
$$
                q_j=\frac{a_x p_{x,x^j}+a_y p_{y,y^j}}{D_{xy}}.
$$
Here $j=i$ is temporarily allowed. These sum to one by (2) and each
is at most $2/D_{xy}$. Discard the directions active for $f$ at
either endpoint. At least half the mass remains. Every remaining
recipient of positive mass is counted and unaligned, since $f$
stays fixed at each endpoint while $h$ changes at one or both.
For each direction $j$ and recipient $uv$ the only possible
source is $u^jv^j$. Each coefficient $a_x/D_{xy}$ or
$a_y/D_{xy}$ is at most one. Hence $uv$ receives at most
$\sum_j(p_{u,u^j}+p_{v,v^j})\le2$, by symmetry and (2). Thus there
are at most four times as many such aligned edges as unaligned ones.

Among the other aligned edges, those with $\lambda_{xy}=1$ have
unit cost. Assign each remaining edge to the endpoint $x$ of
larger $k_x$, breaking ties arbitrarily. Then
$D_{xy}<8k_x\le16s_x$, since $s_x\ge1$ and $A$ omits at most one
direction. Write $r_x$ for the number assigned to $x$. Denote total
cost by $B$ in this counting normalization. We have
$$
 B\ge\frac{L\sqrt m}{16}\sum_{s_x>0}\frac{r_x}{s_x},
 \qquad B\ge\frac{L}{2\sqrt m}\sum_x s_x .
$$
The field on the assigned edges has total magnitude at most
$$
 K\sum_x\sqrt{r_x}
    \le \frac K2\sum_{s_x>0}
             \left(\frac{r_x\sqrt m}{s_x}+\frac{s_x}{\sqrt m}\right)
    \le \frac{9K}{L}B.
$$
Adding the other three types, bounded respectively by $B,4B,B$
for the unaligned, the sending and the unit-cost aligned edges,
proves (3).

## Spectral consequences

For an integer $M\ge2$ use the field
$$
      g_i^{(M)}=M\int_{1-1/M}^1 Q_q U_i\,dq.
$$
It has magnitude at most one and pointwise vector norm at most
$M\pi/2$ by the [bounded field calculation](face-centering.md#a-bounded-vector-field-for-one-sign).
Indeed the coordinates of $Q_q U_i$ are correlations of $f$ under
the product measure of means $qx_j$ with the standardized coordinate
functions, divided by $\sqrt{1-q^2}$. Integrate the resulting bound
on the norm. On a Walsh coefficient of $f$ supported on $S$ of
size $j\ge1$ the field contributes in each direction $i\in S$
at $S\setminus\{i\}$ with multiplier $b_j^{(M)}/j$, where
$$
    b_j^{(M)}=M(1-(1-1/M)^j)\ge\tfrac12\min(j,M).
$$
The last inequality follows by concavity up to $M$ and monotonicity
afterwards.

Write $B(f)=B_{[m]}(f)$. Whenever $L\ge5\pi M$, taking the inner
product with $U$ in (3) yields
$$
 \sum_j\min(j,M)W_j(f)\le16 B(f),\qquad
 \frac M{32}\sum_{j\ge M} W_j(f)\le B_{[m]\setminus\{b\}}(f)    \tag{4}
$$
for any $b$. In the second estimate at least half of the directions
of each support of size $j\ge M$ remain.

We now prove $B(f)\ge1$ for every odd sign. We use
$\|P\|_4\le3^{d/2}\|P\|_2$ for polynomials of degree at most $d$.
For completeness, split off the last bit as $P=A+x_m B$.
Averaging the fourth power and using Cauchy–Schwarz gives
$\|P\|_4^2\le\|A\|_4^2+3\|B\|_4^2$. Induct on the number of bits,
using the degree bounds $d,d-1$.

### Near a signed coordinate

Fix $M_0=128$ and impose $L\ge5\pi M_0$. Suppose for some $b$
and $\sigma\in\{\pm1\}$ we have $t=1-\mathbb E[f\sigma x_b]$
sufficiently small. Since $F=f-\sigma x_b$ is supported on a set of
measure $t/2$, Hölder and the degree bound give
$$
       \|P_{< M_0} F\|_2^2
               \le4\cdot 3^{M_0}(t/2)^{3/2}\le t
$$
for $0\le t\le t_0$ with an absolute $t_0>0$. Indeed pair $F$ with
its projection and use the fourth norm of the projection.
As $\|F\|_2^2=2t$, the second bound of (4) gives at least $4t$
from the directions other than $b$. In direction $b$ centering
gives
$$
       \mathbb E [|U_b|-V_b U_b]\ge
       1-2\mathbb E|U_b-\sigma|=1-2t.
$$
Thus $B(f)\ge1$.

### A uniform gap in degree one

For all remaining odd signs, $W_1(f)\le 1-\kappa$ with an absolute
$\kappa>0$. Otherwise take a sequence with $W_1\to1$ and write
$\ell=\sum_i c_i x_i$ for the linear projection. Then
$\|f-\ell\|_2\to0$ and $\mathbb E\ell^4\to1$ by Cauchy–Schwarz
applied to $f^4-\ell^4$ after factoring $f-\ell$. The sixth moments
of $\ell$ are bounded by $15$ by expanding and counting pairings.
But $\mathbb E\ell^4=3W_1^2-2\sum c_i^4$ forces
$\max_i|c_i|\to1$, contrary to the preceding exclusion.

## A smooth test when the energy is small

Suppose $B(f)<1$. Choose a large integer $M\ge M_0$, depending
only on $\kappa$, and impose $L\ge5\pi M$. Write
$$
        \rho=1-1/M,\qquad u=Q_\rho f,\quad e=f-u,\qquad
        R=\Phi(u),\quad \Phi(t)=(3t-t^3)/2 .
$$
By (4),
$$
      \|e\|_2^2\le16/M,\qquad
      \sum_i\|\partial_i u\|_2^2\le16.
$$
Indeed $(1-\rho^j)^2\le\min(j,M)/M$ and
$j\rho^{2j}\le\min(j,M)$. Also $|u|,|R|\le1$,
$\|f-R\|_2\le(3/2)\|e\|_2$ and
$\sum_i\|\partial_i R\|_2^2\le36$ by the Lipschitz constant of
$\Phi$.

Set $g_i=g_i^{(2)}$ and $Z_i=|g_i|\partial_i R$. We claim
$$
         B(f)\ge 1+3\kappa/4-O(M^{-1/2})
                            -\left|\sum_i\mathbb E V_i Z_i\right| .  \tag{5}
$$
All constants in this estimate are absolute. For $|Z|,|V|\le1$
and $U\in\{0,\pm1\}$ we have
$$
      |U|-VU\ge ZU-VZ-|Z|\mathbf1_{U=0}.
$$
On active edges this uses $|U-Z|=1-UZ$. On edges with
$U_i\partial_i R>0$, $Z_i U_i\ge g_i\partial_i R$.
The possible losses on the other edges, including the last term
above, are at most $2|g_i\partial_i R|$.

On an edge $xy$ with $U_i\partial_i R\le0$ we have
$$
       |\partial_i R|\le 3 |\partial_i u| (|e(x)|+|e(y)|).
$$
If $f$ agrees at the ends, use the vanishing of $\Phi'$ at the
common sign and $|\Phi''|\le3$. If $f$ changes, the order of
the values of $u$ is reversed or tied, so the two errors total at
least two. By exchanging $x,y$, using the pointwise vector bound
$\pi$ on $g$, and applying Cauchy–Schwarz, the sum of these losses
in expectation is $O(M^{-1/2})$. Finally
$$
 \sum_i\mathbb E[g_i\partial_i R]
  =\langle 2(1-Q_{1/2}) f,R\rangle
  \ge\sum_j b_j^{(2)}W_j(f)-2\|f-R\|_2
  \ge 1+3\kappa/4-O(M^{-1/2}).
$$
Here the degree-one multiplier is one, the higher odd multipliers
are at least $7/4$, and $f$ is odd. This proves (5).

### Making the last correlation small

Keep $M$ fixed so that the error in (5) is less than $\kappa/4$.
The two fields $|g_i|$ and $\partial_i R$ have uniformly bounded
sums of squared norms. Moreover
$$
 \sum_i\langle |g_i|,\mathcal L|g_i|\rangle\le
 \sum_i\langle g_i,\mathcal L g_i\rangle
   =\sum_{j\ge1}\frac{j-1}{j}(b_j^{(2)})^2 W_j(f)\le4 .
$$
The inequality uses contraction of differences by absolute value.
For the other field,
$$
 \sum_i\langle\partial_i R,\mathcal L\partial_i R\rangle
       \le \|\mathcal L R\|_2^2=O_M(1).
$$
Indeed Taylor's formula gives
$|\mathcal L R-\Phi'(u)\mathcal L u|\le3\sum_i|\partial_i u|^2$.
The latter sum is at most $\rho^2/(1-\rho^2)$ pointwise by
$\partial_i u=\rho Q_\rho U_i$ and the same Bessel estimate used
for the fields. Also $\|\mathcal L u\|_2\le\max_j j\rho^j$.

Thus projecting each factor of $Z_i$ to degree at most $D$ gives
a product $A_i B_i'$ with
$$
        \sum_i\|Z_i-A_i B_i'\|_1=O_M(D^{-1/2})
$$
by the spectral tail bounds and Cauchy–Schwarz. Choose $D$ making
this less than $\kappa/8$. The products have degree at most $2D$,
and the construction of the tests gives
$$
  \left|\sum_i\mathbb E V_i A_i B_i'\right|
   \le \epsilon\sum_i\|A_i\|_4\|B_i'\|_4
   \le \epsilon\,3^D\sum_i\|A_i\|_2\|B_i'\|_2
   \le 6\pi\epsilon\,3^D.
$$
Choose $\epsilon$ making this less than $\kappa/8$. Now (5)
contradicts $B(f)<1$. All choices depend only on absolute constants,
which proves (1) and the theorem.

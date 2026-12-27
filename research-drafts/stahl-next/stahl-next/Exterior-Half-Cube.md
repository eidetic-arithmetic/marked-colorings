# The whole exterior sign cube gives a constant loss

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The first thresholds](Twice-First-Threshold.md#the-theorem) ·
[Exterior balancing](Exterior-Balancing.md#the-balancing-point) ·
[Exterior characters](Exterior-Characters.md#the-residual-obstruction)

## Result

For a saving on $KG(2n,n-1)$ at demand $1+e(C)$ with
nonnegative integral marks, take **any**
[complementary monotone extension](Opposite-Slices.md#two-distances)
after equalization. Write $r,q,t$ for the first distances
of excess at least three, four, five. Then
$$
                         \boxed{n-q\ge 2r-O(1).}                 \tag{1}
$$
The constant is absolute. We prove this by taking a single
large fixed dimension $D$ for the exterior blocks. Use every
sign pattern with one sign fixed, so many pairs have only a
**one-sided** distance bound. The resulting Gram error
has a prescribed sign on the whole cube. Orthogonal frames
then imply sparsity of this error, and the integrality of the
readings recovers the exceptional groups exactly.

## A lemma on sign matrices

Let $D$ tend to infinity through powers of two. Put
$\Omega=\{-1,1\}^D$, with uniform probability. Use coordinates
$i=0,\ldots,D-1$. Take nonnegative integers $w_i$. Suppose
there is a sign vector $A(z)$ of length $4+\sum_i w_i$
at every $z\in\Omega$, with
$$
 R(z,x)=A(z)\cdot A(x)-\sum_i w_i z_i x_i.
$$
Require
$$
          (z\cdot x)R(z,x)\ge0,\qquad
          R(z,x)=0\quad\text{if }z\cdot x=0 .                 \tag{2}
$$
For all sufficiently large $D$, uniformly in the weights,
one may reverse individual columns and place them in
groups $i$ so that the following hold.

* At each $z$, every column of group $i$ reads $z_i$
  with **one exception in the whole row**. Write $f(z)$
  for the exceptional column, $i(z)$ for its group.
  Each column is exceptional on a fraction $o(1)$ of the
  cube, uniformly over columns.
* Either there is one group $c$ of size $w_c+4$ exceptional
  everywhere, or two groups $c,e$ of sizes $w_c+2,w_e+2$
  with $i(z)=c$ exactly when $z_c=\sigma z_e$ for a fixed
  sign $\sigma$. Every other group $i$ has size $w_i$.

We prove this along arbitrary sequences with $D\to\infty$.
All estimates below are independent of the weights.

### A sparse error

Take an orthogonal frame of $D$ sign vectors $h_j$, for
instance the rows of the iterated tensor power of the
two by two Hadamard matrix. Write $a_j=z\cdot h_j/D$.
Then $\sum a_j h_j=z$ and $\sum a_j^2=1$. Thus
$$
 \left\|A(z)-\sum_j a_j A(h_j)\right\|^2
                   =8-2\sum_j a_j R(z,h_j).
$$
Indeed the weighted linear part cancels, while on the frame
the error is $4I$. All terms $a_jR(z,h_j)$ are nonnegative.

Multiply each coordinate of the whole frame by an independent
uniform random sign. Each individual row is now uniform on
$\Omega$. Taking expectations gives, for every $z$,
$$
          0\le \mathbb E_x (z\cdot x)R(z,x)
             = \mathbb E_x |z\cdot x|\,|R(z,x)|\le4.           \tag{3}
$$
Let $P$ project onto the span of the coordinate functions in
$L^2(\Omega)$ and $H=1-P$. The expected value of
$\sum a_j A(h_j)$ is $(PA)(z)$, applying the projection
separately to each column. Consequently
$$
         B(z)=(HA)(z),\qquad \|B(z)\|^2\le8.
$$
Moreover $\mathbb E_z\|B(z)\|^2\le4$. Indeed the squared
$L^2$ norm of $PA$ equals
$\mathbb E_{z,x}(z\cdot x) A(z)\cdot A(x)$, at least
$\sum_i w_i$ by (3).

Each row of $R$ has support of measure at most
$\lambda=O(D^{-1/4})$. For $|z\cdot x|\le D^{1/4}$ this
uses the central binomial bound $O(D^{-1/2})$ for each
value. Outside this range use (3) and integrality. For
a function $g$ supported on measure $p$ we have
$$
                  \|Pg\|_2\le(3p)^{1/4}\|g\|_2 .              \tag{4}
$$
Test against a unit linear form. Its fourth moment is at
most three by expansion, giving (4) by Cauchy–Schwarz.

Use the probability $L^2$ norm on kernels, with projections
acting on the left or right variable. We have
$$
  R=PR+HRP+HRH,\qquad (HRH)(z,x)=B(z)\cdot B(x).
$$
Restrict to the support of $R$. The first two summands
have norms at most $(3\lambda)^{1/4}\|R\|_2$ each, by
(4) on rows and columns. The last has restricted norm at
most $8\sqrt\lambda$. Thus
$$
                             \|R\|_2=o(1).                     \tag{5}
$$

### Assigning the columns

For any sign column $f$ of $A$ we have
$\|Hf\|_2^2\le\|HRH\|_2=o(1)$, since this kernel is the sum
of the positive rank-one kernels $Hf\otimes Hf$. Write
$g=Pf=\sum a_i z_i$. Now $\mathbb E g^2=1-o(1)$ and
$\mathbb E g^4=1+o(1)$. The latter follows by factoring
$g^4-f^4$, using Cauchy–Schwarz and $\mathbb E g^6\le15$
by expansion. As
$$
              \mathbb E g^4=3(\sum a_i^2)^2-2\sum a_i^4,
$$
some $|a_i|$ is $1-o(1)$. Orient $f$ by reversing its sign
if necessary and assign it to this coordinate $i$. It
disagrees with $z_i$ on measure $p_f=o(1)$ uniformly in $f$.
By (4) applied to $f-z_i$,
$$
         \|Hf\|_2^2\ge4p_f(1-\sqrt{3p_f}).
$$
Summing, the mean total number $m(z)$ of disagreements
at a row is at most $1+o(1)$.

Let $m_i(z)$ count the disagreements in group $i$, let $c_i$
be the group size minus $w_i$, and put $C_i(z)=c_i-2m_i(z)$.
Thus $\sum c_i=4$. Expanding the second row of a comparison,
$$
       \left| R(z,x)-\sum_i C_i(z) z_i x_i\right|\le 2m(x).
                                                                    \tag{6}
$$
The average of $|R(z,x)|$ in $x$ is at most two by (2),
(3), since nonzero inner products have magnitude at
least two. Hence $\sum_i C_i(z) z_i x_i$ has mean absolute
value at most $4+o(1)$, uniformly in $z$. The fourth moment
bound and interpolation give
$\|g\|_2\le\sqrt3\|g\|_1$ for a linear form $g$. By integrality
$$
        \sum_i |C_i(z)|\le\sum_i C_i(z)^2=O(1).
$$
Since $\sum_i C_i(z)=4-2m(z)$, this also bounds $m(z)$
and $\sum_i |c_i|$ by absolute constants.

### Recovering the exceptional groups

The probability of $m(z)=0$ tends to zero. Partition these
rows by their signs on the bounded support of $c$. Within
each part $R(z,x)=4$, so each part has measure at most
$\lambda$. The mean bound now shows $m(z)=1$ with
probability $1-o(1)$.

For **every** fixed $z$, with probability $1-o(1)$ in $x$
we have $R(z,x)=0$, $m(x)=1$ and the exceptional column at
$x$ is correct at $z$. This uses the uniform bound on
$m(z)$ and $\max_f p_f=o(1)$. Thus, with this probability,
$$
              \sum_i C_i(z) z_i x_i=2z_{i(x)}x_{i(x)}.         \tag{7}
$$
In particular the left side has absolute value two with
probability $1-o(1)$. Since its support of coordinates has
bounded size, its absolute value is **always** two. On
squaring the form, the distinct pair products are orthogonal,
so $C(z)$ has a single entry $\pm2$. At a row with $m(z)=1$
this entry is positive. Hence $c$ has one entry four or
two entries two, with all others zero.

If $c$ has its four at group $j$, every one-error row has
its exception in $j$. Then (7) forces $C(z)=2\mathbf e_j$
for every row, because distinct signed coordinates differ
on at least half the cube. This gives the first alternative.

Otherwise write $c,e$ for the two groups of surplus two.
Every one-error row has its exception in one of them.
Among those with exception in $c$, the value $z_c z_e$
is constant up to a set of measure $o(1)$. Indeed fix one
such row and apply (7) to other such rows, obtaining
$z_e x_e=z_c x_c$ outside measure $o(1)$. The same holds
for $e$. Each group therefore occurs on measure
$1/2+o(1)$ and the two values are opposite, since the
two groups exhaust measure $1-o(1)$. Indeed if just one
group occurred, (7) applied at one representative would
already confine almost all one-error rows to half the cube. Write $\sigma$ for
the value for group $c$.

For every fixed $z$, the right side of (7) now agrees
outside measure $o(1)$ with $2z_e x_e$ if $z_c=\sigma z_e$,
and with $2z_c x_c$ otherwise. This again determines the
single entry of $C(z)$ exactly and proves the second
alternative, completing the lemma.

## Exterior hosts and paths

Take a power of two $D$ sufficiently large, $m\ge D$,
$L=\lfloor m/D\rfloor$, $h=m-DL$. Consider $m$ pairs
of exterior points, each with one point in each of two
halves $K,V$. Sign the two choices per pair. Form $D$
blocks of $L$ pairs and leave $h$ pairs extra. In each
block alternate the sign belonging to $K$, and do the
same on the extra pairs.

Use the $2^{D-1}$ hosts $z\in\Omega$ with $z_0=+1$.
Each takes sign $z_i$ on all of block $i$ and $+$ on
the extra pairs. Join two hosts differing in one sign
by a path changing that block one pair at a time in order.
Use all hosts and these paths. The distance to $K$
throughout is within $D$ of $m/2$, since each block
has at most two intervals of constant signs.

Let $s,v$ be nonnegative integers and
$$
                         1\le k_0\le m/2-D .                   \tag{8}
$$
Take two nonempty families of maps on these choices to
binary readings of length $2sm+3+v$. Assume the
[three residual bounds](Exterior-Characters.md#the-residual-obstruction).

1. For one map on a path step the distance is at most $2s+1$.
2. For two maps in the same family at exterior distance
   $d\le m-k_0$ the distance is at most $2sd+2$.
3. For two maps in different families at exterior distance
   $d\ge k_0$ the distance is at least $2sd+1$.

Then **some host has no common reading** between the
two families.

Suppose otherwise. Choose a common reading on each host,
append the parity bit to every reading and pass to signs.
The new distances round the old ones up to even integers.
Write $A(z)$ for the chosen augmented readings and set
$A(-z)=-A(z)$ on the other half of the sign cube. Take
$$
             w_i=2sL+(2sh+v)[i=0] .
$$
Between two physical hosts the exterior distance is
$L(D-z\cdot x)/2$. The error of the augmented inner
product relative to $\sum_i w_i z_i x_i$ equals
$2(2sd+2-D_{\rm aug})$, where $D_{\rm aug}$ is the
augmented Hamming distance. In particular (2) holds.
Indeed if $z\cdot x\ge0$ then $d\le m-k_0$, and if
$z\cdot x\le0$ then $d\ge LD/2\ge k_0$. The sign rule
extends by negation. Apply the sign matrix lemma and
use its column reversals on all readings, including
the path readings.

## Tracking the exceptional column

Consider a path moving one block $j$ outside the
exceptional groups. Take any actual map from either family,
any point on the path and its augmented reading $y$.
Let $u_i$ be the average sign on block $i$, so
$u_i=\pm1$ except possibly for $i=j$, and $u_0=1$.
Write $Y_i$ for the sum of the signs of $y$ in group $i$
and $\alpha_i=Y_i-w_i u_i$, an integer.
Comparison with the common reading at each host gives
$$
       \alpha\cdot z-2z_{i(z)} y_{f(z)}
          \begin{cases}
            \ge0 & \text{if }u\cdot z\ge0,\\
            \le0 & \text{if }u\cdot z\le0 .
          \end{cases}                                          \tag{9}
$$
Indeed the exterior distance to a physical host is
$L(D-u\cdot z)/2$ and the inner product has just the
one exceptional term. The comparison extends to the
other half of the sign cube by negation. Here the
exception is at the same column at $z,-z$.

Both endpoints of this path have positive inner product
with $u$. Applying (9) to them gives
$$
           -2+|\alpha_j|\le
           \sum_{i\ne j}\alpha_i u_i\le4,
$$
where the upper bound follows from the group sizes.
In the stationary groups the middle sum is four minus
twice the number of entries disagreeing with the
prescribed signs. Thus there are at most three such
entries, $|\alpha_j|\le6$ and $\sum_i|\alpha_i|\le16$.

For a uniform $z$ the entry $y_{f(z)}$ therefore equals
$u_{i(z)}$ outside a set of measure $o(1)$, uniformly over
the path readings. In the one-group case
$z_{i(z)}u_{i(z)}=z_c u_c$. In the two-group case it
equals $z_e u_e$ if $u_c=\sigma u_e$, and $z_c u_c$
otherwise. Call the resulting coordinate $a$, so the
expression is $z_a u_a$.

Fix any signs on the support of $\alpha$, both exceptional
groups if present and block $j$. This fixes at most
19 signs. The remaining contribution to $u\cdot z$ is
a sum of independent uniform signs. Thus each strict
sign of $u\cdot z$ occurs with probability bounded below
by an absolute positive constant even with the given
prescription, by the central binomial bound. In particular
both occur outside the exceptional set of measure $o(1)$
above. Applying (9) in both directions gives
$$
                     \alpha\cdot z=2z_a u_a
                     \quad\text{identically}.                 \tag{10}
$$
Consequently all nonexceptional groups have sum $w_i u_i$,
and in all the exceptional groups together precisely one
entry disagrees with the stationary signs. Its group is
$i(B)$ for either endpoint $B$ of the path. At a host
orthogonal to another host $B^*$ with the same exceptional
signs, this entry cannot be $f(B^*)$, by (9) at equality
and (10).

### Forcing a visit to parity

Fix the signs in group zero, the exceptional groups and
the group containing the parity bit. One can join a host
$B$ to an orthogonal host $B'$ by changing $D/2$ of
the remaining blocks successively. Take a map from one
family attaining the chosen common reading at $B$.
Its disagreement in the exceptional groups must change
column along the concatenated path, by the last observation.
At every individual step (10) spends at least $2s$
raw changes in the moving group, which does not contain
parity. Moving the disagreement between two ordinary
columns costs two further raw changes, impossible.

Thus the group $i(B)$ must contain the parity bit. With
two exceptional groups we could choose either group by
choosing $B$, even with $B_0=1$ for coordinate zero.
Only the case of one exceptional group $c$ containing
parity remains. The same argument forces a visit to the
parity column on **every** such concatenated path between
orthogonal hosts, for a map chosen at the start in either
family. A visit at the start itself is allowed.

### Two separated visits

Take a first path and map as above from family one. Stop
at a visit to parity and call its point $P$. Let $j$ be
the block of the path segment containing $P$, choosing
either incident segment at a junction. Hold blocks
$0,c,j$ fixed on a second path, at their signs at $P$
on $0,c$ and an arbitrary constant sign on $j$. On all
other blocks choose a central host with signs opposite
those at $P$. Form two hosts from it by changing disjoint
sets of $D/4$ of these other blocks, one set per host.
These hosts are orthogonal. Join them through the central
host, moving one block at a time. Throughout this path
at least $D-3-D/4>D/2$ whole blocks disagree with $P$.
Thus every point is at distance at least $k_0$ from $P$.

Choose a map from family two attaining the common reading
at the second start. Stop at a visit to parity, say at
$Q$. The readings at $P,Q$ agree throughout group $c$.
In every other group at least one of the two corresponding
blocks is constant. By (10) its reading is constant at
that sign, and the distance within the group is exactly
$2s$ times the number of differing pairs in the block.
Here group zero, if nonexceptional, agrees throughout.
The extra pairs stay fixed. The total raw distance is
therefore $2s d(P,Q)$, contradicting the third bound.
This proves the exterior obstruction.

## Deduction of the threshold bound

Fix one sufficiently large $D$ as above. In the setting
of the [internal matching cube](Exterior-Balancing.md#result)
let $t'$ be its dimension, $m=n-t'$ and $c$ a bound on
the number of non-list readings on that cube. Put
$$
       b=c+10\cdot 2^{D-1}(2^c-1),\qquad
       k_0=\max(1,m-r+b+1).
$$
It is impossible to have $t'>b$ and (8). Indeed the
[application on a cube](Exterior-Characters.md#applying-the-obstruction-on-a-cube)
uses one group of tests per host and only the bounds
$k_0\le d(K,T)\le m-k_0$ on all tested choices and
$b+m-k_0<r$. They hold here. It gives the two families
of residual maps with the three required bounds and
common readings at all hosts, a contradiction.

Finally put $M=n-q$ and $b_*=4+150\cdot 2^{D-1}$.
Suppose $M\le 2r-2(b_*+D+1)$. We have
$M\ge r$ by [the six-point result](Six-Point-Support.md#result),
so in particular $r\ge 2(b_*+D+1)$. When $q\le2r-2$
or $n-t\ge r$, use the
[two internal cubes](Exterior-Characters.md#a-finite-threshold-inequality)
there. Their construction needs only $r\le M\le2r-2$
and the indicated case split. It gives $r\le m\le M$,
$t'>r$ and $c\le4$. Hence $t'>b$ and
$$
                  m-r+b+1\le m/2-D,
$$
contradicting the obstruction. In the other case the
[remaining-case bound](Twice-First-Threshold.md#the-remaining-case)
already gives $M\ge2r-33333$. This proves (1).

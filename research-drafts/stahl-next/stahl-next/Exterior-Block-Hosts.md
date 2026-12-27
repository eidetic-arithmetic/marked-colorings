# A finite obstruction from separated exterior choices

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Three-unit threshold](First-Excess.md#the-interval-has-no-other-changing-labels) ·
[Exterior band](Exterior-Reversal-Band.md#a-general-condition-on-a-full-edge)

## The condition excluded

Suppose we have $2sn+3$ complementary binary labels on
$J(2n,n)$ with Hamming distance at most $2s+1$ on
exchanges. Let $r$ be the least distance with excess at
least three, with excess measured above $2s$ times Johnson
distance.

Split the ground into an internal part of size $2t$ and an
exterior part of size $2m$, $t+m=n$. Write $-x$ for the
internal complement of a $t$-set and $\bar T$ for the
exterior complement of an $m$-set. Fix a nonempty family
$\mathcal X$ of internal choices of Johnson diameter at most
$b$. Take two nonempty subfamilies $\mathcal X_+,\mathcal X_-$
of $\mathcal X$, using $\mathcal X_+$ on the first side and
$-\mathcal X_-$ on the second. Put
$$
                1\le k_0=m-r+b+1\le L=\lfloor m/8\rfloor .
                                                               \tag{1}
$$

In the exterior take sixteen disjoint blocks of size $L$
and index them by $[16]$. Use as hosts the eight-subsets
$S$ of $[16]$ **containing index 1**. The exterior choice
$T_S$ takes the eight indicated blocks and a fixed $h$-set
from the $2h=2(m-8L)$ remaining exterior points.
For each ordered pair of neighboring hosts fix one path
exchanging their two differing blocks, swapping one point
for one point in each of $L$ steps, with all other choices
fixed. Include the first $k_0$ steps of each path among
the exterior choices.

Suppose there are disjoint lists of $s$ labels per internal
point varying on $\mathcal X_+\cup(-\mathcal X_-)$. On all
the indicated exterior choices, and on the two internal
sides, suppose the lists give exactly the internal membership
indicators up to fixed reversals of individual labels.
Denote the remaining readings by $R(x,T)$. They include
any labels left over for internal points of fixed membership.

**At some host $S$ the two sets of residual readings**
$$
     \{R(x,T_S):x\in\mathcal X_+\},\qquad
     \{R(-x,T_S):x\in\mathcal X_-\}
$$
**are disjoint**. The diameter in (1) is on the internal
choices only. In particular, the obstruction does not
require common witnesses across different exterior hosts.

## A statement for arbitrary residual readings

Here is the general form proved below. Use the same hosts
and path prefixes with $1\le k_0\le L$. Let $s$ be a nonnegative
integer. Two exterior choices
are separated when $k_0\le d(T,U)\le m-k_0$. Consider two
nonempty families of maps from these choices into binary
strings of length $2sm+3+v$, for any integer $v\ge0$.
Assume the following Hamming bounds.

* In each map a path step costs at most $2s+1$.
* On separated choices any two maps from the same family,
  possibly the same map, give distance at most $2sd(T,U)+2$.
* On separated choices any maps from different families
  give distance at least $2sd(T,U)+1$.

Then on some host the two families have disjoint readings.
This form needs no complement relation between maps.

Indeed the original hypotheses give these bounds. The exact
lists contribute the whole internal baseline, and any extra
labels left over for points of fixed membership add to $v$.
Within either internal side separated choices have total
distance at most $b+m-k_0<r$. Across the two sides complement
the second entire vertex. The new pair is at distance at
most $b+m-k_0<r$ so the original excess was at least one.

The proof first classifies a small Hamming metric. The
metric alone allows large numbers of copies of a coordinate.
It is essential to test the paths as well.

## The metric on the hosts

Suppose to the contrary that both sides realize a common
reading $R_S$ for every host. Append a parity bit to
each residual reading, rounding all Hamming distances
up to even numbers. Encode the augmented readings
by signs in $\{-1,1\}$, with $A_S$ the augmented $R_S$.
For separated choices the upper and lower bounds now
both give $2sd(T,U)+2$ whenever a common reading is used.

The hosts are representatives of complementary pairs of
eight-subsets, of which there are $N=\binom{16}{8}/2=6435$. Let $D$ be
the $N$ by $16$ matrix whose columns $d_i$ are the
membership signs of index $i$, positive for membership.
Put
$$
                w_i=sL+(2sh+v)[i=1].
$$
The baseline inner product for the hosts is
$\sum_i w_i d_i(S)d_i(S')=2sm+v-4s d(T_S,T_{S'})$.
Here $d_1$ is constant on the hosts, absorbing all $v$
additional labels in this baseline.
Any two distinct representatives are separated. Thus the
matrix $A$ with rows $A_S$ satisfies
$$
                AA^\top=D\operatorname{diag}(w)D^\top+4I .     \tag{2}
$$

## Two linear facts

Let $H$ be orthogonal projection onto the complement of
the column span of $D$.

1. A vector of signs $f$ with $\|Hf\|^2\le4$ agrees with
   some signed $d_i$ except possibly at a single representative.
2. A vector $D\alpha$ taking values $\pm1$ except possibly
   at two representatives equals a signed $d_i$ everywhere.

Extend vectors to all eight-subsets by negation at complements.
For the first fact write $(I-H)f=D\alpha$. On all eight-subsets
the squared residual norm is at most eight. For each $i,j$
there are $M=\binom{14}7=3432$ exchanges of $i$ for $j$
with disjoint endpoint pairs. On one of them the difference
of residuals has magnitude at most $4/\sqrt M$, by the
sum of squares. Hence $\alpha_i-\alpha_j$ is within
$\delta=2/\sqrt M$ of $0,1$ or $-1$. Subtract the least
coefficient from all coefficients, which does not change
the vector, and round each to $0$ or $1$. The resulting
sum $g$ of columns differs from $D\alpha$ pointwise by
at most $16\delta<0.55$.

For the second fact the same rounding is exact, because
for every $i,j$ there is an exchange avoiding all exceptional
eight-subsets. In both cases $g$ must use an odd number of columns.
In the first case even values everywhere would already
cost more than eight in squared residuals. Up to a global
sign one can use at most eight columns by taking the
complementary index set. If three or more occur, at least
nine eight-subsets contain all their indices. On each $|g|\ge3$,
impossible in both facts. Thus $g$ is a signed $d_i$.
In the first fact every mismatch with $f$ costs more than
$1.45^2$ on the representatives, allowing at most one.

## The exceptional labels

Apply the first fact to each column of $A$ by
$HAA^\top H=4H$. Reverse individual columns so each
agrees with its associated $d_i$ apart from a possible
single exceptional position. Call $i$ the block of the
column. For each representative $S$ let $m_S$ count the
columns exceptional there. Then
$$
                 H\operatorname{diag}(m_S-1)H=0 .
$$
In fact $m_S=1$ everywhere. Indeed $D^\top D$ has diagonal
$N$ and off-diagonal $-N/15$, by symmetry and the zero row
sums of $D$. Thus $H$ has constant diagonal $1-15/N>1/2$.
In any row the squared diagonal entry is more than the
sum of the other squared entries since $H^2=H$. Use a
diagonal equation at maximum $|m_S-1|$.

Write $i(S)$ for the block of this unique exceptional
column and $M_i(S)=[i(S)=i]d_i(S)$. If $a_i$ is the
number of columns in block $i$, expanding (2) gives
$$
    D\operatorname{diag}(a-w)D^\top
             =2\sum_i(d_i M_i^\top+M_i d_i^\top).             \tag{3}
$$
Multiplying on the left by $H$ shows $M_i-M_j$ is
in the span of $D$ for all $i,j$, since the row span of
$D$ is the zero-sum hyperplane. Some $M_i$ is zero.
Indeed if all are nonempty the two smallest supports
have total size at most $N/8$. Yet a nonzero linear
combination of the $d_i$ is nonzero at at least $M/2$
representatives, by using two unequal coefficients and
all $M$ exchanges between their points.

Thus each $M_i$ belongs to the span, and $d_i-2M_i$
is a linear sign vector. By the second fact either the
same block $c$ is exceptional on every host or there
are exactly two exceptional blocks $c,e$. In the latter
case for a fixed sign $\sigma$,
$$
                 i(S)=c\quad\Longleftrightarrow\quad
                          d_c(S)=\sigma d_e(S).                \tag{4}
$$
Indeed a proper nonempty support must be an equality
of two signed membership indicators involving its own
index. Two such equalities can be realized simultaneously
unless they are opposite conditions on the very same
pair, since one can prescribe any four memberships on an
eight-subset and complement it if necessary to include 1.

In the first case $a_c=w_c+4$. In the second case
$a_c=w_c+2$, $a_e=w_e+2$. All other $a_i=w_i$.
These follow from (3), since in (4)
$2M_c=d_c+\sigma d_e$, $2M_e=d_e-\sigma d_c$.
The diagonal coefficients are unique by testing the
form on all differences of coordinate vectors in the
row span of $D$.

## An intermediate reading

Take a path from a host $B$ toward $B'=B-i+j$ avoiding
index 1 and all exceptional blocks in its two moving
indices $i,j$. At its $k$th choice $T$ with $0\le k\le k_0$ put
$$
          u_l=(1-k/L)d_l(B)+(k/L)d_l(B') .
$$
For every host $S$ the distance from $T$ to $T_S$ is
the linear interpolation of the endpoint distances,
since the tested host includes each whole block or none
of it. Thus all hosts except the two endpoint hosts
are separated from $T$.

Take any actual augmented residual reading $z$ at $T$
on either side, with the same column reversals as above.
Write $Z_l$ for its sum of signs in block $l$, and $z_S$
for its entry in the unique column exceptional at
$S$. The inner product with $A_S$ at each
separated host gives
$$
         \sum_l d_l(S)(Z_l-w_lu_l)=2d_{i(S)}(S)z_S.            \tag{5}
$$
By the second linear fact, for some index $p$ and sign
$\epsilon$,
$$
                Z_l-w_lu_l=\lambda+2\epsilon[l=p] .
$$
Here $\lambda=0$ by using an unmoving nonexceptional
block of each sign different from $p$, since its count
is bounded by $w_l$.

In each exceptional block $c$ at most three signs of $z$
can disagree with $u_c$, by the size of that block.
Consequently
$$
              \epsilon d_p(S)=d_{i(S)}(S)u_{i(S)}              \tag{6}
$$
except possibly at eight hosts, by (5)
and the at most two untested hosts. Both sides are
linear sign vectors. For the right side this is clear
with just one exceptional block. With two, if
$u_c=\sigma u_e$ then the right side is $u_e d_e(S)$,
and otherwise it is $u_c d_c(S)$, by (4).
They therefore agree everywhere by the support bound
$M/2$.

It follows that $Z_l=w_lu_l$ on every nonexceptional
block and there is **exactly one sign differing from
the indicated $u_l$ in the exceptional blocks combined**.
Its block is $i(B)=i(B')$. Indeed in the single-block
case $Z_c=(w_c+2)u_c$. In the two-block case the block
assigned to $B$ has $Z_l=w_lu_l$ and the other one has
$Z_l=(w_l+2)u_l$. In particular, by (5) and (6), that one
differing sign cannot be in the column exceptional at
any separated host.

## Two paths

Let $p_0$ be the block of the appended parity bit.
Choose the moving indices away from $p_0$ as well.
Use a map on the first side realizing the chosen reading
of $B$, keeping the same map through the path prefix. At the start the
single differing sign is in the column exceptional at
$B$, whereas after $k_0$ steps that column cannot
be used since $B$ is separated. On every step $Z_i,Z_j$ change
by $-2s,+2s$, already requiring $2s$ raw changes.
Thus when the differing sign changes position, one
of the two positions must be the parity bit by the
raw step bound $2s+1$.

With two exceptional blocks, choose $B$ assigned to
the block different from $p_0$, which makes this
impossible. The same contradiction applies with just
one exceptional block $c$ unless $p_0=c$.

Finally take two such paths starting at $B,C$ with
$d_c(B)=d_c(C)$ and with disjoint pairs of moving
blocks. Require the two pairs of endpoint hosts to be
disjoint. For example choose three
disjoint pairs of indices avoiding $1,c$, let $B$
contain just the first of each pair and contain $c$,
and make $C$ by exchanging the third pair. Use the
first pair for the path from $B$, the second for the
path from $C$. All choices on the two paths are
separated across the paths, by linear interpolation
in both variables. At most one host has the parity
bit as its exceptional column. We may avoid this host at
both starts by
choosing the remaining members of $B$ among the other
indices, always including index 1.

Use a witness of $B$ in the first family and a
witness of $C$ in the second. Each path has a
position at which the single differing sign is in
the parity bit, on the first change of that sign's
position. Compare these two positions, with exterior
choices $T,U$. The entire exceptional block agrees.
On every other block at least one reading is constant
throughout that block. Hence the sums $w_l u_l$ give
the Hamming distance exactly, and the result is
$2sd(T,U)$ by the same interpolation. This is impossible
by the cross-side lower bound $2sd(T,U)+1$. This proves
the obstruction.

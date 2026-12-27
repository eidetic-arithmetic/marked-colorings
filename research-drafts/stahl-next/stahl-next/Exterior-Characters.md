# Exterior choices at nearly half the diameter

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Balancing an internal cube](Exterior-Balancing.md#result) ·
[Block hosts](Exterior-Block-Hosts.md#a-statement-for-arbitrary-residual-readings) ·
[Middle of a four-unit interval](Four-Exterior-Gap.md#result)

## The bound

In the [actual marked setting](Opposite-Slices.md#two-distances)
use any complementary monotone extension. Let $r,q,t$ be the
first distances of excess at least three, four and five.
Then
$$
    \boxed{\quad n-t\ge r\ \text{ or }\ q\le2r-2
        \quad\Longrightarrow\quad n-q\ge2r-O(r^{4/5}).\quad}   \tag{1}
$$
The constant is absolute, independent of the equalized
point weight. We give a finite version below.

The new construction uses $D^2$ exterior choices, each a
transversal of a matching in $D$ blocks. Two different
choices disagree on nearly half the blocks. The two paths
needed for the obstruction may now move in **the same**
blocks. We order their moves so the distance across the
paths is the largest possible at their given block counts.

## A family of signs

Let $D$ be a power of two at least 64. Use the field $F$
of size $D$ and the $N=D^2$ hosts $z=(a,b)\in F^2$.
Use one column for each $i\in F$, including the constant
column at zero. Its values are
$$
                d_i(z)=(-1)^{\operatorname{Tr}(ai+bi^3)},
$$
with the absolute trace to the binary field. The columns
are orthogonal. The products $d_i d_j$ on unordered
distinct pairs are orthogonal to constants and to one
another. Indeed characters sum to zero unless trivial,
and $i+j,i^3+j^3$ determine $ij$ when $i+j\ne0$.
The trace pairing is nondegenerate since the trace is a
nonzero polynomial of degree less than $D$ and multiplication
by a nonzero element permutes the field.

Any two rows differ at between $D/2-\sqrt D$ and
$D/2+\sqrt D$ positions. It suffices to bound the sum
of the signs in any nonzero row by $2\sqrt D$ in absolute
value. This is immediate for $b=0$. Otherwise square the
sum, writing the two arguments as $i,i+u$. At fixed $u$
the varying trace is
$$
             \operatorname{Tr}\big(bu i^2+bu^2 i\big)
             =\operatorname{Tr}\big(((bu)^{D/2}+bu^2)i\big).
$$
The sum over $i$ vanishes unless $bu=b^2u^4$, giving
at most four values of $u$. This proves the bound.

## Rigidity in the column space

Let $P$ be orthogonal projection onto the span of the
columns, $H=1-P$. All norms in this paragraph are counting
norms unless an average is indicated.

* Every sign vector $f$ with $\|Hf\|^2\le4$ agrees with a
  signed column except at most once.
* A vector in the column space which is a sign except at
  most twice is a signed column everywhere.

For the second assertion, the square minus one lies in the
span of the constant and all products of two distinct
columns. The orthogonal projection onto that space has
constant diagonal $(1+\binom D2)/N<1/2$. A vector in that
space supported at most twice must vanish since each
squared entry is at most this diagonal times its squared
norm. By orthogonality of the products all cross coefficients
in the square vanish, proving the claim.

For the first write $g=Pf=\sum c_i d_i$, $u=\sum c_i^2$.
Thus $1-4/N\le u\le1$, and with expectation uniform over
hosts,
$$
  2(u^2-\sum c_i^4)
        \le\mathbb E(g^2-1)^2
        \le(\sqrt D+1)^2\,4/N ,
$$
by the product orthogonality, $|g|\le\sqrt D$ and $f^2=1$.
For $v=\max|c_i|$ this gives
$$
              1-v^2\le(4+2(\sqrt D+1)^2/u)/N\le 2.7/D .
$$
Hence $v>0.97$. The closest signed column differs from
$f$ at $h=N(1-v)/2<0.7D$ hosts. Since $P$ has diagonal
$1/D$, projecting a vector supported on $h$ hosts retains
at most $h/D$ of the squared norm, by Cauchy–Schwarz.
Apply this to the difference from the signed column to get
$$
                          4h(1-h/D)\le4.
$$
Concavity excludes $2\le h\le0.7D$, as required.

## The exterior paths

Take an exterior set of $2m$ points, split into $K,V$
of size $m$, and put
$$
            L=\lfloor m/D\rfloor,\qquad
            a_*=L(D/2-\sqrt D)-D .
$$
Take $m$ pairs, one point from each half, and use one
member of each pair at a time. Make $D$ blocks of $L$
pairs, leaving $h=m-DL$ extra pairs. Label the two choices
in a pair by $+,-$, alternating the sign belonging to $K$
in the order of pairs within each block, likewise on
the extra pairs. A host $z$ takes sign $d_i(z)$ throughout
block $i$ and takes $+$ in the extra pairs.

Between each two different hosts change their differing
blocks one pair at a time, in rounds visiting each such
block once before returning to the first. Within a block
allow either the forward or reverse order of the pairs,
chosen separately in each block. Use all these paths.

Assume $1\le k_0\le a_*$. Every host is at distance
between $k_0$ and $m-k_0$ from every other host. The
same holds between every point on one path and every
host except its two endpoints. Indeed if a fraction
$\theta$ of all steps has been taken, the number changed
on each moving block differs by at most one from
$\theta L$. The distance to a fixed host therefore differs
from the linear interpolation by at most $D$. Also every
tested choice has distance between $k_0$ and $m-k_0$ from
$K$, since on each block the choices are constant on at
most two intervals, and hence the imbalance between halves
is at most two per block and one on the extra pairs.

## The residual obstruction

On these choices take two nonempty families of maps
to binary strings of length $2sm+3+v$, with $s,v$
nonnegative integers. Require the following three bounds.

1. In one map the Hamming distance on a path step is
   at most $2s+1$.
2. For any two maps from the same family it is at most
   $2sd+2$ at exterior distance $d\le m-k_0$.
3. For any maps from different families it is at least
   $2sd+1$ at exterior distance $d\ge k_0$.

Then on some host the two families have disjoint sets
of readings. The third bound is deliberately one-sided
in $d$. We will use it for the comparison across paths.

Suppose otherwise. Choose a common reading on each host,
augment all strings by the parity bit, and use signs.
As in the [metric calculation](Exterior-Block-Hosts.md#the-metric-on-the-hosts)
the matrix $A$ of chosen augmented readings satisfies
$$
        AA^\top=\sum_i w_i d_i d_i^\top+4I,\qquad
        w_i=2sL+(2sh+v)[i=0].
$$
Indeed between any two different hosts the augmented
distance must be $2sd+2$. Each column of $A$ has squared
projection onto $H$ at most four, by $HAA^\top H=4H$.
Reverse signs once per column so it agrees with some
$d_i$ except at most once, and place it in group $i$.

There is exactly one exceptional column at each host.
In fact the exception counts $m_z$ satisfy
$H\operatorname{diag}(m_z-1)H=0$. Since $H$ has
diagonal $1-1/D>1/2$, the squared diagonal entry in
each row dominates the sum of the remaining squares.
Use the diagonal equation at maximum $|m_z-1|$.

Let $i(z)$ be the exceptional group, $M_i(z)=[i(z)=i]d_i(z)$
and $a_i$ the size of group $i$. Expanding the Gram identity,
$$
         \sum_i(a_i-w_i)d_i d_i^\top
                  =2\sum_i(d_i M_i^\top+M_i d_i^\top).
$$
Multiplication on the left by $H$ and on the right by
$d_j$ gives $HM_j=0$. Thus $d_i-2M_i$ is a signed
column by rigidity. A nonempty proper support of $M_i$
has size exactly $N/2$, so there are just two possibilities.

* One group $c$ is exceptional everywhere. Then $a_c=w_c+4$.
* Two groups $c,e$ are exceptional, with
  $i(z)=c$ precisely when $d_c(z)=\sigma d_e(z)$ for some
  sign $\sigma$. Indeed the equality events from the two
  supports are complementary, so the two products of
  columns agree, forcing the same unordered pair. Now
  $2M_c=d_c+\sigma d_e$ and $2M_e=d_e-\sigma d_c$,
  giving $a_c=w_c+2$ and $a_e=w_e+2$.

All other groups have size $w_i$ by the same identity.

## Tracking the exceptional sign

Use a path whose endpoints $B,B'$ agree on the exceptional
groups and the group of the parity bit. At a point on it let
$u_i$ be the average sign of the choices on block $i$ and
let $y$ be an actual augmented reading there. Write $Y_i$
for its sign sum in group $i$, $y_z$ for its entry in the
column exceptional at host $z$.

At each host $z$ at distance between $k_0$ and $m-k_0$
from this point, comparison to its common reading gives
$$
             \sum_i d_i(z)(Y_i-w_i u_i)=2d_{i(z)}(z)y_z .      \tag{2}
$$
Indeed the inner product without the exceptional flip must
be corrected by the single term on the right. The baseline
is exactly the block sum $\sum_i w_i u_i d_i(z)$.
At most two hosts are untested, so rigidity implies
$Y_i-w_i u_i=2\epsilon[i=j]$ for some sign $\epsilon$
and one group $j$.

In the exceptional groups together at most three entries
of $y$ can disagree with the fixed prescribed signs $u_i$,
by their sizes. Thus $\epsilon d_j(z)=d_{i(z)}(z)u_{i(z)}$
except possibly at five hosts. The right side is a signed
column. With two groups it equals $u_e d_e$ if
$u_c=\sigma u_e$ and $u_c d_c$ otherwise. Hence equality
holds everywhere by orthogonality. It follows that

* $Y_i=w_i u_i$ on every nonexceptional group,
* exactly one sign in all the exceptional groups together
  disagrees with $u_i$, in group $i(B)=i(B')$,
* by (2) that sign cannot occupy a column exceptional at
  a tested host.

Start with a map in one family attaining the common reading
of $B$. At first the differing sign is in the column
exceptional at $B$. At $B'$ it must have moved. On each
step a nonexceptional moving group already spends $2s$
raw changes by its prescribed sum. Moving the differing sign
costs two further changes unless one is the parity bit.
In the two-group case choose $B$ assigned to a group
different from that of the parity bit, making this
impossible. In the one-group case we must have the parity
bit in group $c$. The required endpoints always exist since
fixing at most three character values achieved at $B$ leaves
at least $N/8$ hosts, by linearity over the binary field.

## Two paths moving in the same blocks

Choose four different hosts $B,B',C,C'$ with the same
sign on $c$, avoiding the at most one host at which the
parity bit is exceptional. Use paths $B\to B'$ and
$C\to C'$ with maps from different families attaining
the common readings at the two starts. In each moving
block arrange the changes so the plus positions on the
first path are always an initial segment, those on the
second a final segment. These are among the allowed orders.

If the two plus counts in a block are $a,b$, its
contribution to the exterior distance is
$$
                           \min(a+b,2L-a-b).
$$
It is the **maximum** distance at these counts. It is at
least the distance averaged under any coupling of two
random constant signs on the block with these marginal
plus fractions, counting a disagreement as $L$. We need
the lower bound $k_0$ on the total distance throughout.
For a point of either path, interpolate its endpoints
with probabilities given by the fraction of rounds
completed, including the partial round proportionally.
The interpolated plus counts differ from the actual ones
by at most one per block per path. More precisely if a
fraction $\theta$ of a round has been completed on $w$
moving blocks, the sum of the absolute errors on that
path is $2w\theta(1-\theta)\le D/2$. Thus the distance
is at least the average of the four endpoint distances
under independent interpolation, less $D$, since the
displayed minimum is 1-Lipschitz in each count. This
gives $d\ge a_*\ge k_0$.

On each path stop when the differing sign first reaches
the parity bit. The two readings agree on the entire
exceptional group. On every other group of length $2sL$
the prescribed sums give plus counts $2sa,2sb$, so the
group costs at most $2s\min(a+b,2L-a-b)$. The constant
group at zero, if nonexceptional, agrees throughout.
The total raw distance is therefore at most $2sd$,
contradicting the cross-family lower bound. This proves
the residual obstruction.

## Applying the obstruction on a cube

In the setting of the [internal matching cube](Exterior-Balancing.md#result)
write $t'$ for its dimension and $m=n-t'$ for the exterior
size. Suppose $c$ bounds the number of non-list readings
on that cube. Set
$$
       b=c+10D^2(2^c-1),\qquad k_0=\max(1,m-r+b+1).
$$
Then it is impossible that $t'>b$ and $k_0\le a_*$.

Indeed apply the [two product measures](Exterior-Balancing.md#the-balancing-point)
with the present $D^2$ hosts. We have $b<r$ and every
tested choice has distance between $k_0$ and $m-k_0$ from
$K$. The [error detection](Exterior-Balancing.md#every-erroneous-coordinate-is-detected-by-the-reading)
and [restriction to two faces](Exterior-Balancing.md#a-common-face-for-all-the-tests)
use only these bounds and $b+m-k_0<r$. This gives the two
families of residual maps with a common reading at every
host. Explicitly keep one map for each corner of a restricted
face, removing the exact lists outside the fixed error pairs.
The pairs fixed to the same choice across the two faces
supply the extra length $v$. Within a family the internal
distance is at most $b$, so the excess is at most two when
$d\le m-k_0$. Across families complement one whole vertex,
so the distance is at most $b+m-d<r$ when $d\ge k_0$.
The original excess is then at least one. All internal
distance costs in the original comparison are paid exactly
by the removed lists. The path step bound holds by keeping
the internal corner fixed. This contradicts the residual
obstruction.

## A finite threshold inequality

With $r,q,t$ as in (1) put $M=n-q$. For every power of
two $D\ge64$, if either hypothesis in (1) holds then
$$
     M>\frac{r-b-1-3D/2}{1/2+1/\sqrt D},
                      \qquad b=4+150D^2 .                       \tag{3}
$$
When $q\le2r-2$ one may use $b=1+10D^2$.

Suppose otherwise. Since $M>0$ we have $r>b+1+3D/2$,
and $M\le2r-2$. We exhibit a matching cube with
$r\le m\le M$, $t'>b$ and at most four residual readings.

* If $q\le2r-2$, [the middle of a shortest four-unit
  interval](Four-Exterior-Gap.md#result) gives such a cube
  with $m=M$, $t'=q>r$ and just one reading. The recovery
  there needs only $r\le M\le2r-2$, since odd excess at
  distance $M$ is at most three. The lower bound on $M$
  follows from the [opposite-slice inequality](Opposite-Slices.md#two-distances).
* If $m=n-t\ge r$, then $t'=t\ge2r-1$,
  $t-q=M-m\le r-2$ and $q=t-M+m>m$. The
  [five-unit cube](Exterior-Balancing.md#application-to-five-units)
  therefore applies with four readings. In particular
  $m<2(r-1)<t$ and $2(r-1)\ge M$, as required for
  the rank test and the disjoint comparisons.

But in either case the supposed bound on $M$ gives
$$
       m-r+b+1\le m/2-m/\sqrt D-3D/2
                \le \lfloor m/D\rfloor(D/2-\sqrt D)-D=a_* .
$$
This is impossible by the cube obstruction. Taking $D$
between $r^{2/5}$ and $2r^{2/5}$ for sufficiently large
$r$ proves (1). The remaining regime is $q\ge2r-1$ and
$n-t<r$.

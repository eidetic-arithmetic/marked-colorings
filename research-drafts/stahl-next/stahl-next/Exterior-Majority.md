# One-sided comparisons beyond half the exterior diameter

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full sign cube](Exterior-Half-Cube.md#a-lemma-on-sign-matrices) ·
[The two separated visits](Exterior-Half-Cube.md#two-separated-visits)

## A relaxed sign matrix lemma

The [sign matrix lemma](Exterior-Half-Cube.md#a-lemma-on-sign-matrices)
holds with the following weaker assumptions. Allow $D$ to
tend to infinity through **all** positive integers. Fix $C$
independent of $D$ and the nonnegative integer weights $w_i$.
For sign rows $A(z)$ of length $4+\sum_i w_i$ indexed by
$z\in\{-1,1\}^D$, let
$$
             R(z,x)=A(z)\cdot A(x)-\sum_i w_i z_i x_i .
$$
Require only
$$
 \begin{aligned}
        (z\cdot x)R(z,x)&\ge0 && (z\cdot x\ne0),\\
        |R(z,x)|&\le C && (|z\cdot x|\le D^{1/4}).
 \end{aligned}                                                 \tag{1}
$$
In particular **no exact equality on any off-diagonal pair
is assumed**. The conclusions remain exact for sufficiently
large $D$. After fixed sign reversals the columns split into
groups, predicting $z_i$ in group $i$. There is one erroneous
column $f(z)$ per row, in a group $i(z)$. Each column has
error probability $o(1)$ under uniform rows. The surpluses over
$w_i$ are either a four in a single group, or twos in two
groups $c,e$ with the error in $c$ precisely for
$z_c=\sigma z_e$ for some fixed sign $\sigma$.

### From mean error to dictators by duality

As in the [assignment argument](Exterior-Half-Cube.md#assigning-the-columns)
let $P$ be projection onto the coordinate functions in the
uniform probability space, $H=1-P$. Then
$$
 0\le \mathbb E_{z,x}|z\cdot x|\,|R(z,x)|
     =\mathbb E\|PA\|^2-\sum_i w_i
     =4-\mathbb E\|HA\|^2\le4.
$$
On $|z\cdot x|\le D^{1/4}$ use the second bound of (1)
and the central binomial estimate for the probability of
this interval. On the remaining pairs divide by $D^{1/4}$.
Thus $\mathbb E|R|=O_C(D^{-1/4})$.

For any real function $h$ with $|h|\le1$ and $Ph=0$, and
any sign column $f$,
$$
 (\mathbb E hf)^2\le \|\mathbb E h A\|^2
            =\mathbb E_{z,x}h(z)h(x)R(z,x)\le \mathbb E|R|.
$$
By duality for the quotient of $L^1$ by the linear forms
this proves the existence of a linear form $g$ with
$\|f-g\|_1=o(1)$ uniformly in the column. Its second
moment is bounded since the fourth moment estimate gives
$\|g\|_2\le\sqrt3\|g\|_1$. The fourth moment is therefore
bounded too and interpolation gives $\|f-g\|_2=o(1)$.
In particular $\|Hf\|_2=o(1)$.

The [same fourth and sixth moment calculation](Exterior-Half-Cube.md#assigning-the-columns)
now places each column within probability $o(1)$ of its
assigned signed coordinate. Orient and group the columns
accordingly. Since $\mathbb E\|HA\|^2\le4$, the same
projection estimate for sparse functions gives mean number
of errors $\mathbb E m(z)\le1+o(1)$.

### Typical rows suffice

Use $m_i(z)$ for the errors in group $i$, $c_i$ for the
surplus over $w_i$, and $C_i(z)=c_i-2m_i(z)$. We have
$$
       \Big|R(z,x)-\sum_i C_i(z) z_i x_i\Big|\le2m(x).        \tag{2}
$$
Call a row typical if $\mathbb E_x |R(z,x)|\le D^{-1/8}$.
Their fraction tends to one. On each such row the linear
form in (2) has bounded first moment, hence bounded second
moment. Thus by integrality $\sum_i|C_i(z)|=O(1)$. Since
$\sum_i C_i(z)=4-2m(z)$ we get $m(z)=O(1)$ on typical
rows and so $\sum_i|c_i|=O(1)$ too.

The mass of zero-error rows is $o(1)$. Indeed partition
them by their signs on the bounded support of the surplus.
Within each part $R=4$, and $\mathbb E|R|=o(1)$.
The mean bound now gives $m(z)=1$ with probability $1-o(1)$.

Apply the [exceptional group argument](Exterior-Half-Cube.md#recovering-the-exceptional-groups)
to **typical** rows. In detail, for each such row $z$
and with probability $1-o(1)$ in $x$, we have
$R(z,x)=0$ by integrality, $m(x)=1$, and the error at
$x$ is correct at $z$, giving
$$
                    \sum_i C_i(z)z_i x_i=2z_{i(x)}x_{i(x)} .
$$
The bounded support makes the absolute value on the left
identically two. Thus $C(z)$ has one entry $\pm2$.
A typical one-error row yields the two alternatives for
the surplus. With two surplus groups, among typical
one-error rows in each group the product $z_c z_e$ is
constant outside measure $o(1)$ by this same identity.
The groups each occupy half the cube up to $o(1)$, so
the two values are opposite. Thus the asserted error
assignment holds outside measure $o(1)$ in either case.

### Recovering every row

Fix an arbitrary $z$. Write $\xi_i=z_i x_i$, uniform
independent signs. On $\sum_i\xi_i>0$, except for
measure $o(1)$ in $x$, (1) and (2) give
$$
                  \sum_i C_i(z)\xi_i\ge-2,                     \tag{3}
$$
since $m(x)=1$. The positive part of the coefficient
vector has sum at most four, since $C_i(z)\le c_i$ and the
surplus is nonnegative. Put $a_i=\max(-C_i(z),0)$.
If $\|a\|_2>12$, the event
$\sum_i a_i\xi_i>6$ has probability bounded below by
an absolute constant, by the second and fourth moment
bounds and symmetry. This event and $\sum_i\xi_i>0$
are both increasing, so their intersection has probability
bounded below too. Here positive correlation follows by
conditioning on one sign and inducting, since the two
conditional means both increase. This contradicts (3).
We conclude that $\|a\|_2\le12$, giving by integrality
$\sum_i|C_i(z)|=O(1)$ and $m(z)=O(1)$ **everywhere**.

For such a fixed $z$ and outside measure $o(1)$ in $x$,
the exact value of $R(z,x)$ is consequently
$$
            \sum_i C_i(z) z_i x_i - 2z_{i(x)} x_{i(x)}.
$$
Indeed the exceptional column at $x$ avoids the bounded
set of errors at $z$. In this expression use the typical
assignment for $i(x)$, determined by the signs at the
surplus groups. Fixing these signs and the signs on the
support of $C(z)$ leaves both strict signs of $z\cdot x$
with probability bounded below, since only boundedly many
signs have been fixed. By (1) the displayed expression
must vanish for each such prescription. The last term
before subtraction is $2z_c x_c$ in the one-group case.
In the two-group case it is $2z_e x_e$ if $z_c=\sigma z_e$
and $2z_c x_c$ otherwise. Thus $C(z)$ is determined exactly,
giving the claimed unique error at every row.

## An exterior obstruction across a gap

For sufficiently large multiples of four $D$ take the
[hosts and paths](Exterior-Half-Cube.md#exterior-hosts-and-paths),
with $m=LD+h$, $0\le h<D$ and $L\ge2D$. Keep the three
residual bounds in that statement with
$$
                       1\le k_0\le m/2+L/4.                  \tag{4}
$$
Add the condition that, on hosts $z,x$ with
$|z\cdot x|\le D^{1/4}$, any two common readings,
one at each host, have Hamming distance
$2sd+O(1)$, with a fixed absolute constant and $d$ the
exterior distance. Then some host has no common reading.

Indeed otherwise form the same augmented rows, with
$w_i=2sL+(2sh+v)[i=0]$ and negation on virtual hosts.
The bounded error assumption gives the second part of (1).
For $z\cdot x\ge1$ on physical hosts the distance is at
most $m/2-L/2\le m-k_0$. For $z\cdot x\le-1$ it is at least
$m/2+(L-h)/2\ge k_0$. This proves the first part of (1)
and gives the exceptional groups by the lemma.

In [tracking the exceptional column](Exterior-Half-Cube.md#tracking-the-exceptional-column)
use the one-sided comparisons (9) there only with
$u\cdot z\ge1$ or $u\cdot z\le-1$, respectively. They hold
by the same distance calculation. The endpoints of one
moving block have inner product at least $D-2$ with $u$,
and after fixing at most 19 signs both ranges still occur
with probability bounded below. This proves (10) there
unchanged.

Use pairs of hosts differing in $D/2+2$ blocks for the
two paths, holding the prescribed signs fixed as before.
At the end of a path, keeping the starting exceptional
column would give inner product error four by (10) and
the exceptional sign flip. But the inner product of the
two host words is $-4$, requiring error at most zero.
Thus the same argument forces a visit to parity. For
the [second path](Exterior-Half-Cube.md#two-separated-visits)
change disjoint sets of $D/4+1$ blocks about the central
host, leaving at least $3D/4-4$ whole blocks of disagreement
with the first visit throughout. Their contribution alone
exceeds $m/2+L/4$ for large $D$. This gives the same
contradiction.

### What this requires from an internal cube

For example, suppose there is a matching cube on $t'=n-m$
internal pairs with **exact** disjoint lists of $s$ labels
per point at **every host and path point**, predicting
those membership indicators up to fixed sign reversals.
Take complementary binary labels with the exchange bound,
and let $r$ be the first three-unit distance. For the fixed
$D$ above and $b=10\cdot 2^{D-1}$ this implies, when
$t'>b$, $b<r$, $L\ge2D$,
$$
                        r<m/2-L/4+b+1.                          \tag{5}
$$
To see this, suppose the reverse weak inequality holds.
Balance just the ten [support tests](Exterior-Balancing.md#two-elementary-tools)
on residual readings per host, using product measures on
the $b$-skeleton. Their supports on either face at a host
are connected by steps of distance at most one and have
diameter at most two by exact payment for all the internal
lists. Thus there are common residual readings. The two
faces give the three bounds as in the
[cube application](Exterior-Characters.md#applying-the-obstruction-on-a-cube)
with $k_0=\max(1,m-r+b+1)$, satisfying (4).

In the central range $|z\cdot x|\le D^{1/4}$ the two lengths
$d+b,m-d+b$ are each at most $2r-2$ for large $D$, by the
supposed inequality and $m=LD+h$. Splitting each into two
lengths below $r$ bounds the excess by four, hence on the
original pair it lies in $[-1,4]$ by complementation.
Using same-face representatives for the upper bound and
opposite-face representatives for the lower gives just the
additional bounded-error hypothesis of the obstruction.
This proves (5), a proportional gain beyond $m\ge2r-O(1)$
under the stated uniform list hypothesis.

The [earlier error detection](Exterior-Balancing.md#every-erroneous-coordinate-is-detected-by-the-reading)
uses two distances strictly below $r$ at the same exterior
choice. It does not supply the uniform lists in (5) when
$m\ge2r$.

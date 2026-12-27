# Four losses on every matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On twelve points, take any nonnegative integer weights of sum $W$ and
$W+3$ intersecting families of five-sets. Count missing incidences
against $1+e(S)$, with repeated losses at a set counted separately.
For **every** perfect matching at least four losses occur on sets
taking at most one point from each pair. In particular the total loss
is at least $\lceil4\cdot33/8\rceil=17$.

The point of the local assertion is that losses through any of the
prescribed pairs are free. For instance one can delete a family
concentrated at an unmarked point at order thirteen if, after deleting
the center, all but three of its exceptions contain a pair from one
matching. Such a family is impossible in a saving.

[A sharper bound](five-losses.md#theorem) gives five retained
losses by a finite analysis of equality. The four-loss proof
here needs no enumeration of signs.

## Reduction to an inequality on six bits

Use the [cube orientations](matching-cube.md#from-a-coloring-to-signs)
for this matching, with $m=6,d=1$. For losses $l,l'$ on an edge and
its opposite, the bounds on $D_i\pm T_iH$ have right sides
$1+w_i+2l$ and $1+w_i+2l'$, in some order. Bound their maximum by
$1+w_i+2(l+l')$. In the sum over vertices and coordinates each loss
occurs at both endpoints of both edges. Thus for $R$ retained losses,
$$
 U:=J(H)+\sum_c C(f_c)\le3+R/8,\qquad C(f)=I(f)-1 .
$$
We prove $U>27/8$. Throughout, $H$ is odd, $|H|\ge1$, and
$H-\sum_c f_c$ is linear. No other properties of the weights enter.

Put $h=\operatorname{sgn}H$ and
$$
 Q=\tfrac38 P_3+\tfrac{19}8 P_5
   =\tfrac38(1-P_1)+2P_5
$$
on the odd subspace. If $h$ is not a signed degree-five monomial,
we will show
$$
 C(f)\ge\langle Qf,h\rangle \tag{1}
$$
for each odd sign $f$, strictly unless $f$ is a signed coordinate.
Then
$$
 U\ge\langle H,(\sum_i T_i+Q)h\rangle
   =\mathbb E\big[|H|(27+13hP_1h)/8\big]
   \ge 27/8 .
$$
Here $hP_1h\ge-3/2$ pointwise by the
[residual inequality calculation](matching-cube.md#proof-of-the-residual-inequality).
The result is strict by (1) unless every sign is a signed coordinate.
In that case $H$ is linear and $J(H)\ge5$. The
[exceptional monomial](#the-monomial-case) will be treated directly.

## A tilted sign inequality

Use the two parity halves from the
[sign calculation](matching-cube.md#proof-of-the-sign-inequality).
Write $a,b$ for their vectors of conditional expectations of $xf$,
$d=a\cdot b$ and $r=|a|^2+|b|^2$. Thus
$$
 C(f)=2(1-d),\quad
 \|P_1 f\|_2^2=(r+2d)/4,\quad \|P_5 f\|_2^2=(r-2d)/4.
$$

If one half agrees with a signed coordinate, count the $t$ antipodal
pairs on the other half where $f$ differs from that coordinate.
Then $C(f)=t/4$. Each such change contributes $255/1024<1/4$ to
the triangle bound for $\|Qf\|_1$. Indeed for a change at $\pm y$
its odd increment $u$ equals $2$ at $y$, $-2$ at $-y$ up to sign,
and vanishes elsewhere. Then
$P_1u(x)=x\cdot y/16$ and
$P_5u(x)=(-1)^j x\cdot y/16$ at Hamming distance $j$ from $y$,
up to the same sign. Substitute in $Q$ and average with multiplicities
$\binom6j$. This proves strictness for $t>0$.

Otherwise each of $64|a|^2,64|b|^2$ is at most 54. More precisely
it is at most 48 unless the absolute coordinates multiplied by eight
are $(7,1,1,1,1,1)$ or $(3,3,3,3,3,3)$ up to order, by the same
[half-cube proof](matching-cube.md#proof-of-the-sign-inequality).
The former type differs from a signed coordinate on one antipodal
pair. The latter is the sign of the sum of the six aligned coordinates
on that half. Indeed their expected absolute sum must be at least
$18/8$, attained only on the parity half where the aligned product
is positive, and there are no ties there.

By orthogonality
$$
 256(C(f)^2-\|Qf\|_2^2)=988-1326d+1024d^2-343r.
$$
For $r\le102/64$ this is positive by completing the square. For
$r=108/64$ it is positive if $64d\le32$ or $64d\ge52$.
It remains to consider both vectors of the two displayed types,
with $32<64d<52$.

* Two sevens must occupy the same position with the same sign.
  The signs of the five other entries differ at an odd number of
  places, since the two changed representatives have opposite parity
  and can be oriented alike in the common coordinate. Thus $64d$
  is 44 or 48 in this range. The two changes give
  $\|Qf\|_1\le2\cdot255/1024<1/2\le C(f)$.
* In the mixed case $64d=36$, with all signs aligned. By coordinate
  signs and permutation we have $8a=(3,3,3,3,3,3)$ and
  $8b=(7,1,1,1,1,1)$, interchanging the halves if necessary. On
  the positive half $f$ is the sign of the sum. On the negative
  half $f=x_1$ except at the two points with all other coordinates
  opposite to $x_1$. Substitution gives $\|Qf\|_1=95/128<7/8=C(f)$.
  To compute the mean take $x_1=1$ and $j$ minus signs among the
  other five, with multiplicity $\binom5j$. Use
  $P_1 f=(a+b)\cdot x/2$ and $P_5 f=(-1)^j(a-b)\cdot x/2$.
* With two all-three vectors the aligned products are opposite.
  Here $64d=36$, with a single sign difference. The resulting $f$
  is majority on the other five aligned coordinates. Indeed the
  sixth term on each half can be omitted without changing the
  sign. In those five coordinates let $s$ be the sum and $p$ the
  product. Then
  $Q f=3(\operatorname{sgn}s-3s/8)/8+3p/4$.
  Its sign is $p$, its mean absolute value is $57/64$, and its
  minimum absolute value is $27/64$. Unless $h=p$, one antipodal
  pair of disagreements costs at least $2(27/64)/32>1/64$,
  giving (1) strictly since $C(f)=7/8$.

This proves (1) in all required cases.

## The monomial case

Suppose $h$ is a signed degree-five monomial. We have
$J(H)\ge J(h)=1$ and
$\sum_c\langle f_c,h\rangle=\langle H,h\rangle\ge1$.
For $t=|\langle f,h\rangle|$ we claim
$$
 C(f)\ge\tfrac52 t
 \quad\text{except possibly at } (t,C)=(3/8,7/8),
$$
with strictness at $t=1/4$. If one half is a signed coordinate
then $C(f)\ge4t$ by counting changes. Otherwise use
$$
 C(f)=2-r+4\|P_5f\|_2^2\ge5/16+4t^2 .
$$
Here $t$ is a multiple of $1/16$ by pairing antipodes, and $C$
a multiple of $1/8$. For the latter, the quotient of the cube
by antipodes has degree six. The number of antipodal edge pairs
with a sign change is even, since changing one antipodal pair of
signs preserves its parity and a coordinate has 16 changing pairs.
Divide by 16 for $I(f)$.

For $t\le 1/8$ or $t\ge1/2$ the quadratic exceeds $5t/2$.
Rounding up to eighths at the remaining multiples of $1/16$ leaves
only $t=4,5,6$ in units of $1/16$ to check, including strictness
at four. At six the lower bound is $7/8$. At four or five, $C\le
5/8$ or $C\le3/4$, respectively, would force $r>102/64$ by the
same identity, hence both half vectors have squared norm $54/64$.
The only costs in question are $5/8,3/4$, requiring $64d=44,40$.
The latter is impossible by the type calculation above, and the
former has two sevens in the same signed coordinate, giving every
degree-five coefficient at most $1/8$ in absolute value.

If at most one exception occurs the sum of costs is at least
$5/2-1/16>19/8$. Three exceptions cost $21/8$. With exactly two,
the others must supply total absolute coefficient at least $1/4$,
costing strictly more than $5/8$. Indeed equality would require
positive terms with $C=5t/2$ summing to $5/8$, so each $t$ is a
multiple of $1/4$ by the two integrality conditions. Strictness at
$1/4$ excludes that. This proves $U>27/8$ also in this last case.

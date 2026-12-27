# Five losses on every matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Pair twelve points in any way. For nonnegative integer point
weights of sum $W$, take $W+3$ intersecting families of five-sets.
The deficit against $1+e(S)$ on sites choosing at most one point
of each pair is **at least five**, counting missing incidences.
Consequently the deficit on all sites is at least
$\lceil 5\cdot33/8\rceil=21$, since a uniform matching retains a
given site with probability $8/33$.

This strengthens the [four-loss bound](cube-loss.md#theorem).
In the equality case the deficits would all lie in one direction
of the cube. The number of changing signs is then constant in
that direction, contradicting the presence of just four losses.

## The cube budget

Use the [cube representation](matching-cube.md#from-a-coloring-to-signs).
Vertices of the six-cube choose one of each pair and edges represent
the five common choices. For each color choose an odd sign $f_c$
positive on the endpoints of every edge paid by that color.
Let $H$ be $\sum_c f_c$ minus the linear function $2e(x)-W$ of
the chosen points. Then $H$ is odd with odd integer values. Write
$T_i$ for the average over the two ends in direction $i$, $w_i$
for the weight of that pair and $D_i$ for the number of changing
signs. With deficits $l,l'$ on an edge and its opposite,
$$
 D_i-T_iH\le1+w_i+2l,\qquad
 D_i+T_iH\le1+w_i+2l'.
$$
Indeed on the edge the number of colors positive at both ends is
$(W+3+T_i\sum_c f_c-D_i)/2$ and must reach the demand less $l$.

Use uniform averages. Put $C(f)=I(f)-1$, where $I$ is total
influence, $J(H)=\sum_i\|T_iH\|_1$, and $M=\sum_c C(f_c)$.
Summing $D_i+|T_iH|\le 1+w_i+2(l+l')$ gives
$$
                    J(H)+M\le3+R/8
$$
for $R$ retained losses, since each loss occurs at four ends
in this sum. We prove that if the left side is at most $7/2$
then $H$ is a signed degree-five monomial, $J(H)=1$, $M=5/2$,
and all colors except signed coordinates are independent of the
omitted coordinate. For $R\le4$ equality is then required at every
edge, including in the estimate using $l+l'$.

## Two finite sign inequalities

Let $P_j$ denote the degree-$j$ Walsh projection and put
$Q=\tfrac12 P_3+\tfrac52 P_5$. We use these facts for odd signs
on six bits. Signed coordinates have $C=0$ and $Qf=0$.

1. For every other sign, $C>\|Qf\|_1$ with just two exceptional
   profiles. The first has $C=1/4$, $\|Qf\|_1=65/256$. Up to
   sign and changes of input signs, $16Qf$ in order of Hamming
   distance from the all-positive point is
   $25,-10,3,0,-3,10,-25$.
   The second has $C=7/8$, $\|Qf\|_1=15/16$, with the sign of
   a signed degree-five monomial. The magnitude of $16Qf$ in
   order of distance on those five coordinates from some fixed
   pattern is $5,13,17,17,13,5$.
2. For a signed degree-five monomial $p$ omitting coordinate $i$,
   write $t=|\langle f,p\rangle|$ and $\delta=C-5t/2$.
   Outside signed coordinates the following table is exhaustive
   for $\delta\le1/8$. A yes means independence of $i$ is required.

| $8C$ | $16t$ | $32\delta$ | Independent | Check count |
|---:|---:|---:|---|---:|
| 2 | 1 | 3 | | 96 |
| 3 | 2 | 2 | yes | 5 |
| 6 | 4 | 4 | yes | 7 |
| 7 | 5 | 3 | | 60 |
| 7 | 6 | $-2$ | yes | 6 |

[The check](five_losses.cpp) uses the conditional means $a,b$
of $xf(x)$ on the two parity halves. Each half has sixteen
independent sign choices on antipodal pairs. As in the
[half-cube calculation](matching-cube.md#proof-of-the-sign-inequality),
the degree-one and degree-five coefficient vectors are $(a+b)/2$
and $(a-b)/2$, indexing the latter by omitted coordinate. Also
$C=2(1-a\cdot b)$. Thus at $x$ of parity $\pi=\prod x_i$,
$$
      Qf(x)=f(x)/2-(a+b)\cdot x/4+\pi(a-b)\cdot x .
$$
Normalize the even half under permutations and even numbers of
input sign changes, taking the first of each orbit. Use every odd
half, omitting cases with $|a|<|b|$ since changing one input sign
interchanges the halves. There are 37 even representatives and
1,404,880 tests. The two exceptional profiles in part 1 occur
16 and 6 times. The last column in part 2 counts tests with a
specified omitted coordinate, trying all six. Use
`leancap-run bash replay-five-losses.sh`. All computations are
integral. The arrays store $16a,16b$ and $64Qf$, and the cost
is scaled by 2048.

## At a monomial or one change from it

Suppose $J(H)+M\le7/2$. Put $h=\operatorname{sgn}H$.
Always $J(H)\ge J(h)=6-I(h)$.

First let $h$ be a signed monomial $p$ of degree five. Then
$J(H)\ge1$ and the sum of the $t$ over colors is at least
$\langle H,p\rangle\ge1$ since the subtracted term is linear.
Therefore the sum of the gaps $\delta$ is at most zero. At most
two negative gaps can occur since three cost $21/8>5/2$.
With none the table does not allow the required coefficient.
With one, every other positive gap is at most $2/32$, allowing
at most one further $t=2/16$, insufficient with $6/16$.
With two, the remaining terms must give at least $4/16$ at
gap at most $4/32$ in total and cost at most $6/8$. They must
use one row with $16t=4$ or two with $16t=2$. Thus $M=5/2$
and all non-coordinate colors are independent of $i$. Equality
$J(H)=1$ gives $H=h$, since on every edge in direction $i$
the signs agree and the magnitudes are at least one.

Next suppose $h$ differs from $p$ at exactly one antipodal pair.
Now $J(h)=5/4$, since flipping that pair replaces five sign
changes by one among the incident edges at each point. If
$H=h$, the sum of $t$ is at least $15/16$ by taking the inner
product with $p$. With $M\le9/4$
the total gap is then at most $-3/32$, forcing two negative
gaps. The remaining cost at most $1/2$ cannot give the required
$3/16$ by the table. To justify $H=h$ in this case we give the
magnitude bound next.

## The tilted estimate

Let $\alpha=\|P_1h\|_2^2$. For every odd sign $h$,
$hP_1h\ge-3/2$ pointwise by the [six-bit kernel bound](matching-cube.md#proof-of-the-residual-inequality).
Since $\sum_i T_i+Q$ has multipliers $5,7/2,7/2$ on the three
odd levels, self-adjointness gives
$$
 J(H)+M\ \ge\
 \tfrac72+\tfrac32\alpha+
 \mathbb E[(|H|-1)(\tfrac72+\tfrac32 hP_1h)]
       -\sum_c\big(\langle Qf_c,h\rangle-C(f_c)\big)_+ .
 \tag{1}
$$
Indeed $Q$ kills the linear term, and
$\langle T_i H,h\rangle\le\|T_iH\|_1$. The multiplier of
$|H|-1$ is at least $5/4$.

For $h$ one change away from $p$, $\alpha=6/256$ since changing
one antipodal pair changes every linear coefficient by $1/16$
in magnitude. In the second exceptional profile at least one
antipodal pair disagrees with its sign. Its possible excess in
(1) is at most $1/16-5/256=11/256$, or $11/224$ of its cost.
For the first profile the excess is at most $1/64$ of its cost.
If $H\ne h$ the magnitude term is at least $5/64$. But
$$
       \tfrac32\cdot6/256+5/64>
                            \tfrac{11}{224}\cdot\tfrac94.
$$
This proves the required magnitude bound.

## All other signs

Suppose $h$ differs at two or more antipodal pairs from every
signed degree-five monomial. In the second exceptional profile,
an excess is possible only if $h$ differs from its sign exactly
at the two antipodal pairs of minimum magnitude. Indeed each
such disagreement costs $5/256$ and the next smallest costs
$13/256$. In this case $\alpha=20/256$. Both flips agree in
the five relevant coordinates and cancel in the sixth. The
excess is at most $6/256$, or $3/112$ of the cost. Even using
this fraction for every color gives total excess at most
$(3/112)(7/2)<(3/2)(20/256)$. This contradicts (1).

It remains to consider excess from the first profile only.
Even if there is no excess the inequality is strict unless
$\alpha=0$ and every color attains equality
$C(f_c)=\langle Qf_c,h\rangle$. In that event the same analysis
below applies to any non-coordinate color attaining equality.
If there are only signed coordinates then $H$ is linear,
giving $J(H)=5$ or more.

For the first profile, attaining or exceeding $C$ requires
agreement with the sign of $Qf$ wherever nonzero, since the
margin is $1/256$ and one disagreement costs at least $3/256$.
For the second profile equality is impossible, since a total
disagreement cost $16/256$ cannot be formed from $5,13,17$ in
units of $1/256$.

Normalize the first profile as displayed. The even-half vector
of $h$ is $(3/8,\ldots,3/8)$. The coordinates of its odd-half
vector sum to $-3/2$, independently of the ten undecided signs
at distance three. Thus the six linear coefficients sum to
$3/8$. After multiplying by 16 they are integers of the same
parity, since a change of one antipodal pair changes each by
one in these units. Their squares sum to at least 12 unless
all are one. In the first case $\tfrac32\alpha>M/64$ already
using $M\le7/2$. In the second case the degree-five vector has
all entries $5/16$, giving $I(h)=3-2\alpha+2\|P_5h\|_2^2=33/8$.
Now $M\le7/2-15/8=13/8$ and again $\tfrac32\alpha>M/64$.
This contradicts (1) in all remaining cases.

## Why four losses are impossible

Only the monomial case remains. For $R\le4$ every bound on
$D_j+|T_jH|$ must be tight. In a direction $j\ne i$ the
average $T_jH$ is zero, so the two original inequalities use
the smaller of the two opposite deficits. Their sum in the
upper bound can give equality only when both vanish. In
direction $i$ the absolute average is one and $D_i$ is
constant since only signed coordinates can change there.
There is an unaffected pair of opposite edges in this direction.
Equality there forces equality with the same right side on
every edge in the direction, leaving no losses. This contradicts
the four losses needed to attain $7/2$.

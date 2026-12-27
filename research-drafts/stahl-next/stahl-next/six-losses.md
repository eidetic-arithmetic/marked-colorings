# Six losses on every matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For any pairing of twelve points, any nonnegative integer point
weights totaling $W$, and any $W+3$ intersecting families of
five-sets, the total deficit against demand $1+e(S)$ on the 192
sets taking at most one point per pair is **at least six**.
Count missing incidences with multiplicity. In particular at least
$\lceil6\cdot33/8\rceil=25$ incidences are missing on the whole
ground, by averaging over pairings. Each site survives with
probability $192/792=8/33$.

We extend the [five-loss argument](five-losses.md#the-cube-budget).
The new tests compare one color with the residual sign, then sum
the number of changes separately in each direction. Run
`leancap-run bash replay-six-losses.sh`. The [verifier](six_losses.cpp)
uses the [same enumeration](cube_signs.hpp) of odd signs as
[the earlier check](five-losses.md#two-finite-sign-inequalities).
All arithmetic in the tests is integral.

## The residual sign

Take the [six-cube representation](matching-cube.md#from-a-coloring-to-signs).
An odd sign $f_c$ for each family is positive at the endpoints of
each edge it covers. Let $H$ be $\sum_c f_c$ minus the linear
function $2e(x)-W$ on choices of one point per pair. Thus $H$ is
odd and odd-integer-valued. Put $h=\operatorname{sgn}H$,
$C(f)=I(f)-1$, $M=\sum_c C(f_c)$ and $J(H)=\sum_i\|T_iH\|_1$,
where $I$ is total influence and $T_i$ averages over an edge in
direction $i$. If at most five incidences are missing, then by
[the cube budget](five-losses.md#the-cube-budget)
$$
             J(h)+M\le J(H)+M\le B=29/8.
$$
The first inequality holds edge by edge. Also $J(h)=6-I(h)\ge1$
since the odd Walsh levels are 1, 3 and 5. If all colors are signed
coordinates, $H$ is linear and $J(H)\ge5\|H\|_1\ge5$. Thus some
color has positive cost $C$.

Write $P_j$ for degree-$j$ projection and set
$$
 Q=\tfrac58P_3+\tfrac{21}8P_5,\quad
 \alpha=\|P_1h\|_2^2,\quad m_x=B+\tfrac{11}8h(x)P_1h(x).
$$
The [kernel bound](matching-cube.md#proof-of-the-residual-inequality)
gives $m_x>0$. For each antipodal vertex pair put
$t_x=(|H(x)|-1)/2$. Use one copy of each antipodal edge pair as
well, testing signs at the actual adjacent ends. Then
$$
 J(H)+M=B+\tfrac{11}8\alpha+\mu
            -\sum_c(\langle Qf_c,h\rangle-C(f_c)),
 \qquad
 16\mu=\sum_x t_x m_x+\sum_{xy:\,h(x)\ne h(y)}|t_x-t_y| .
 \tag{1}
$$
In fact $\sum_iT_i+Q=B\,\mathrm{Id}+\tfrac{11}8P_1$ on odd
functions, and $Q$ kills the subtracted linear term. In replacing
$\langle T_i H,h\rangle$ by $\|T_iH\|_1$, the only slack occurs
on changing edges. Such an edge and its opposite give
$4|t_x-t_y|/64$.

Choose a positive-cost color $f$ maximizing
$\rho=(\langle Qf,h\rangle-C(f))/C(f)$. Signed coordinates
contribute zero to the sum in (1). Necessarily
$$
  C(f)\le B-J(h),\qquad
  \rho\ge0,\qquad
  \rho(B-J(h))\ge\tfrac{11}8\alpha+\mu. \tag{2}
$$
If $H\ne h$, write $d_x$ for the number of directions changing
$h$ at $x$. Then
$$
 16\mu\ge\min\{2\min_x m_x,\ \min_x(m_x+d_x)\}.
$$
The first bound applies if at least two increments are present,
including at the same vertex pair. The second covers one increment.

## Comparing one color to the residual sign

Use [the conditional coefficient vectors](matching-cube.md#proof-of-the-sign-inequality)
$a,b$ of $f$ on the even and odd halves. In particular
$C(f)=2(1-a\cdot b)$ and
$$
  Qf(x)=\tfrac58 f(x)-\tfrac5{16}(a+b)\cdot x
                           +(\textstyle\prod_i x_i)(a-b)\cdot x .
$$
Use one of the 37 representatives on the even half, any sign
assignment on the odd half, and omit $|a|<|b|$ as flipping an
input sign swaps the halves. This normalization acts on $h$ at
the same time. The arrays store $16a,16b$. Keep $0<C\le21/8$.
The following are the only cases with nonnegative margin
$8192(\|Qf\|_1-C)$.

| $8C$ | Margin | Tests | Least nonzero $256\lvert Qf\rvert$ |
|---:|---:|---:|---:|
| 2 | 72 | 16 | 44 |
| 7 | 896 | 6 | 52 |

In the second row $Qf$ has no zeros and its sign is a signed
monomial of degree five. Both rows and the pointwise bound
$|f-P_1f|\le(20/3)C(f)$ are checked in `test`. For each row start
with the sign of $Qf$ (positive at zeros) and switch any subset of
antipodal pairs charging $2|256Qf(x)|$ per switch against the
margin. This enumerates exactly the $h$ with $\rho\ge0$, including
all choices on zeros.

Of 17,398 pairs tested, 516 pass (2) with $\mu$ set to zero.
**None** pass with the lower bound for $H\ne h$, so $H=h$.
For each direction $j$ let $r_j(h)$ count its changing antipodal
edge pairs out of sixteen. Distinguish a coordinate $i$ omitted by
a signed degree-five monomial $p$ maximizing $t=16\langle h,p\rangle$.
The remaining rows from `candidate` are as follows, with $i$ first.

| $8J(h)$ | $t$ | $r(h)$ | Tests |
|---:|---:|---|---:|
| 8 | 16 | 0,16,16,16,16,16 | 6 |
| 10 | 15 | 1,15,15,15,15,15 | 192 |
| 11 | 14 | 2,14,14,14,14,16 | 60 |
| 12 | 14 | 2,14,14,14,14,14 | 60 |
| 13 | 14 | 0,14,14,14,14,14 | 6 |
| 15 | 5 | all six fifth coefficients of magnitude $5/16$ | 192 |

In the last row $\alpha=24/1024$. A color with positive surplus
$\langle Qf_c,h\rangle-C(f_c)$ must have $8C=2$. Indeed the other
profile would disagree in at least eleven pairs, costing at least
$11\cdot104>896$. With $8C=2$ it agrees everywhere on the nonzeros
and has surplus $72/8192$. By (1) there must be at least four such
colors, as $11\cdot24>3\cdot72$.

Every such color passes the same test (2) with $\mu=0$ since
their ratios agree. The check gives a common oriented point $y$,
the coordinate signs of the linear coefficients of $h$, all of
magnitude $1/16$. At this point $h(y)=1$ and
$(f_c-P_1 f_c)(y)=13/8$ for each of those colors. This description
of $y$ commutes with all the input symmetries. After selecting four
colors the remaining cost is at most $(29-15)/8-4/4=3/4$. Thus
$$
  5/8=(h-P_1h)(y)=\sum_c(f_c-P_1 f_c)(y)
        \ge 4\cdot13/8-(20/3)(3/4)=3/2,
$$
a contradiction.

## Summing changes by direction

For each remaining target, record for every positive-cost color
the triple
$$
        (c,s,r)=(8C(f),16\langle f,p\rangle,r(f)).
$$
The first two entries are integral by the half-cube formulas
(or directly by the counts of changes and signs). Their sums
must satisfy $\sum c\le29-8J(h)$ and $\sum s=t$, since the
subtracted term is linear. Signed coordinates contribute zero
to both. Use the same sign enumeration, taking each omitted
coordinate in turn, either sign for $s$ and all permutations of
the five other change counts. The check first tabulates the largest
$|s|$ at each cost, then maximizes their sum for any budget by
splitting it in all ways, allowing repetition and unused budget.
This gives `best`, used to discard terms and partial collections
that cannot reach the target. The search takes triples in a fixed
order with repetition.

For an antipodal edge pair $e$ in direction $j$ let $D_e$ count
the changing colors, $w_j$ be the total weight in pair $j$, and put
$$
   a_e=|T_j h|,\qquad 2u_e=D_e-1-w_j+a_e.
$$
Here $a_e$ is one on an unchanged pair and zero otherwise.
The two [opposite demands](five-losses.md#the-cube-budget) give
integer lower bounds $u_e,u_e-a_e$ for the losses there, in
some order. Integrality also follows by subtracting the number
of positive colors on both ends from each demand. Put $u_j$
equal to the sum in direction $j$. Necessarily
$$
 \begin{aligned}
 u=\sum_j u_j&=\sum c+8J(h)-24,\\
 2u_j&\equiv\sum r_j(f)-r_j(h)\pmod {16},\\
 \sum_j\big[(u_j)_++(u_j+r_j(h)-16)_+\big]&\le5.
 \end{aligned}
$$
Indeed $\sum_e D_e=16(W+3+M)$, each signed coordinate contributes
zero or sixteen changes per direction, and the positive parts
can only decrease when summed inside a direction. In particular
$u-5\le u_j\le5$. Trying all integers in these intervals gives
the following counts.

| $8J(h)$ | Available triples | Collections meeting the coefficient and budget | Passing the direction test |
|---:|---:|---:|---:|
| 8 | 114 | 316 | 1 |
| 10 | 17 | 35 | 0 |
| 11 | 18 | 32 | 0 |
| 12 | 6 | 5 | 0 |
| 13 | 0 | 0 | 0 |

The sole collection has $h=p$ and uses
$(7,4,(10,4,4,4,4,4))$ once and $(7,6,(0,6,6,6,6,6))$ twice.
Only the first sign can change in direction $i$ among these
three and $h$. Their sum minus $h$ is linear, hence the difference
of the first sign across direction $i$, oriented from $-1$ to $+1$
in that coordinate, is constant. It cannot change on exactly
ten of sixteen pairs. This excludes five losses.

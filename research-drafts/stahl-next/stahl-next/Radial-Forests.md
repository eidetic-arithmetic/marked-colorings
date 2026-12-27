# A polynomial between the spanning trees and the perfect matchings

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[One-change forests](Exchange-Forests.md#the-forest-theorem) ·
[The winding identity](Exchange-Forests.md#a-winding-identity)

## A second prescribed pattern on a spanning tree

For every antipodal signing of the $m$-sets of $2m$ points,
$m\ge2$, there is a Johnson path to a complement whose exchanges
form a spanning tree and whose colors change everywhere
**except at two consecutive steps**. The signed integral for
this pattern equals the one for changes at every step.

We will also give a sufficient inequality for a one-change
geodesic. For this it suffices to control a weighted sum over
spanning trees with some prescribed pairs of same-color steps.
The two extreme patterns do not enter the required estimate
as unknowns.

## Two polynomials

Use the notation and differential forms of
[the reflection calculation](Exchange-Forests.md#reflection-in-the-middle-exterior-power),
with $n=2m$ and $P=dB$, $Q=dC$. Define
$$
  Z(s)=\frac{(-1)^{m-1}}{W(A)}
    \int_{S^{n-1}}\operatorname{tr}\big(J B (Q+s C^2)^{m-1}\big).
$$
For an $n$-form on the ball, $\iota_E$ denotes contraction with
the radial vector field $E(x)=x$. Define
$$
  Y(s)=\frac{(-1)^{m-1}}{n W(A)}
    \int_{S^{n-1}}\iota_E\operatorname{tr}\big(J P (Q+s C^2)^{m-1}\big),
$$
using the extensions of the forms to the ball before contracting.

Both polynomials have degree at most $m-1$. They satisfy
$$
          (m-s) Z(s)+s Z'(s)=m(1-s)Y(s).                         \tag{1}
$$
In particular
$$
               Z(1)=4^{1-m},\qquad Z'(1)=-(m-1)4^{1-m}.          \tag{2}
$$
Indeed the value follows from $Q+C^2=-B^2$ on the sphere and
the winding identity. The derivative follows from (1).

To prove (1) set $D=Q+sC^2$. The product rule gives
$dD=s(DC-CD)$ and the same formula for $d(D^j)$ with $D$
replaced by $D^j$. By graded cyclicity and commutation with $J$,
$$
 d\operatorname{tr}(J B D^{m-1})
     =\operatorname{tr}\big(J(P+s(CB+BC))D^{m-1}\big).
$$
On tangent vectors to the unit sphere the middle factor is
$(1-s)P$. Also $\iota_E B=\iota_E C=0$ and $\iota_E P=2B$.
Thus contracting the last displayed form with $E$ and then
integrating on the sphere gives, after multiplication by
$(-1)^{m-1}/W(A)$,
$$
                       n(1-s)Y(s)+2s Z(s).
$$
On the left we get $nZ(s)+2sZ'(s)$. Indeed the coefficient of
$s^j$ in the form before applying $d$ has zero radial contraction
and scales by $r^{n+2j}$ under $x\mapsto rx$. Its radial derivative
therefore multiplies it by $n+2j$, by the formula
$\mathcal L_E=d\iota_E+\iota_E d$. This proves (1).

## The two forced coefficients

Write
$$
      Z(1-z)=\frac{1}{W(A)}\int_{S^{n-1}}
         \operatorname{tr}\big(J B(B^2+z C^2)^{m-1}\big)
          =\sum_{j=0}^{m-1} b_j z^j.
$$
Then
$$
                  b_0=4^{1-m},\qquad b_1=(m-1)4^{1-m}.
$$
Every term in $b_1$ has the same integral by cyclicity, since
the total degree $n-1$ is odd. We conclude that
$$
         \int_{S^{n-1}}\operatorname{tr}(J B^{2m-3}C^2)
                = W(B)\ne0 .
$$
Now the [forest argument](Exchange-Forests.md#reading-a-forest-from-a-nonzero-term)
gives the asserted spanning tree.

## An exact derivative counting detours

Count all ordered perfect matchings together with initial
transversals, so the total count is $N=n!$. Write $L$ for the
number with exactly one change and that change last. For each
of these $L$ paths take any one of its first $m-1$ steps, say
$i\to j$, and any point $t$ different from $i,j$. The step can
be replaced by two exchanges through $t$. If $t$ is present,
exchange $t\to j$ and then $i\to t$. Otherwise exchange
$i\to t$ and then $t\to j$. Let $K$ count all these choices in
which the extra intermediate vertex has the color of the two
ends. Then
$$
   Z(0)=Y(0)=\frac L N,\qquad
   Y'(0)=-\frac{K}{nN},\qquad
   Z'(0)=-\frac{(m-1)L+K/2}{(m+1)N}.                            \tag{3}
$$

The constant terms follow from (1) and
[the matching calculation](Exchange-Forests.md#the-matching-term).
In $Y'(0)$ exactly one $Q$ has been replaced by $C^2$.
The remaining $m-1$ two-forms already use $n-2$ distinct
differential indices. Odd degree at every
point and total degree $n+2$ require exactly one point of degree
three and all others of degree one. That point must be used by both
steps in $C^2$, since the two-form edges are disjoint. Thus the
two steps comprise one of the specified detours, with $i,j$ the
two missing differential indices.

For each such detour the factor relative to the direct two-form
step in the matching calculation is $-x_t^2$. To see the sign,
temporarily omit the color restrictions. On the ball the
homogeneous extension (1) of $A$ from the reflection calculation
satisfies
$$
                  A^2=-|x|^2 dA+d(|x|^2)\wedge A.
$$
This follows by writing $A=r^2 A_{S}$ in polar coordinates
and using $A_{S}^2=-dA_{S}$. In the $i,j$ exchange entry the
$dx_i\wedge dx_j$ coefficient on the right is the corresponding
$dA$ coefficient times $-\sum_{t\ne i,j}x_t^2$. On the left
each $x_t^2$ arises in just the unique order through $t$ specified
above. Restoring the restrictions keeps both steps exactly when
this intermediate color is correct.

The contraction with $E$ of the Euclidean volume form gives
sphere area, so the mean of $x_t^2$ is $1/n$. This gives the
formula for $Y'(0)$. Comparing coefficients of $s$ in (1)
proves the last identity in (3).

## An intermediate sum that must be negative at failure

The coefficient $b_j$ counts with signed weights the spanning
tree terms having a distinguished change, followed cyclically
by $m-1$ pairs of steps. Exactly $j$ of the pairs have two
same-color steps and the rest have two changes. The positions
of these pairs are summed.

Equations (3) imply
$$
 \sum_{j=0}^{m-2}(m-1-j)b_j
       =(m-1)Z(0)+Z'(0)
       =\frac{m(m-1)L-K/2}{(m+1)N}.                             \tag{4}
$$
Since $0\le K\le(m-1)(2m-2)L$, this weighted sum is positive
exactly when $L>0$. In particular a failure would require
$$
             \sum_{j=2}^{m-2}(m-1-j)b_j
                          =-(m-1)^2 4^{1-m}.                     \tag{5}
$$
Thus any strict improvement over this value suffices.
No positivity of the individual unknown coefficients is assumed.

## The omitted last coefficient can be negative

The zero weight of $b_{m-1}$ in (4) is useful. At $m=4$,
(2) and (3) give
$$
       b_3=\frac{K-14L}{10N}+\frac5{64}.
$$
Here is an antipodal coloring with $b_3=-11/33600$.
The loop counts ordered matchings and initial transversals by
listing the departures followed by the arrivals.

~~~python
from itertools import permutations
from fractions import Fraction

masks = [x for x in range(128) if x.bit_count() == 4]
c = {}
for j, x in enumerate(masks):
    c[x] = (0x4add8cad1 >> j) & 1
    c[255-x] = 1-c[x]

L = K = 0
for p in permutations(range(8)):
    x = sum(1 << i for i in p[:4])
    s = c[x]
    k = 0
    for i, j in zip(p[:3], p[4:7]):
        y = x ^ (1 << i) ^ (1 << j)
        if c[y] != s:
            break
        for t in range(8):
            if t not in (i, j):
                u = j if (x >> t) & 1 else i
                k += c[x ^ (1 << t) ^ (1 << u)] == s
        x = y
    else:
        L += 1
        K += k
assert (L, K) == (3888, 22800)
print(Fraction(K - 14*L, 10*40320) + Fraction(5,64))
~~~

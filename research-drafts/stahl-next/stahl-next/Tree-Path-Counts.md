# The sharp number of alternating tree paths

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[One-change forests](Exchange-Forests.md#the-forest-theorem) ·
[Two consecutive same-color steps](Radial-Forests.md#the-two-forced-coefficients)

## The sharp bound

Let $n=2m\ge4$ and color the $m$-sets of $n$ points antipodally
by two signs. Count ordered Johnson paths to a complement whose
$n-1$ exchanges form a spanning tree on the points. A path is
specified by its initial vertex and its ordered exchanges.

* At least **$2(n-1)!$** such paths change sign at every step.
  Equality holds exactly for membership of a single point,
  up to reversing the signs.
* For any prescribed two consecutive steps, at least $2(n-1)!$
  such paths preserve the sign at those steps and change it at
  every other step.
* If there is no one-change geodesic, at least
  **$2(n-3)(n-1)!$** such paths change sign at every step.

In fact the two counts in the first two assertions agree after
a signed weighting. Suppressing the weights loses the most on
a star. The equality argument uses the possibility of changing
the center for just two steps.

## The signed weight of a tree

Retain $A,B,C,J$ and the orientation from the
[reflection calculation](Exchange-Forests.md#reflection-in-the-middle-exterior-power).
In either prescribed pattern form the integral of the trace of
$J$ times the word in $B,C$, with $B$ at changes and $C$ at
the other steps, reading the path from right to left in the
matrix product. By [the winding identity](Exchange-Forests.md#a-winding-identity)
and [the second pattern](Radial-Forests.md#the-two-forced-coefficients)
the absolute value in each case is
$$
                         4 n!\operatorname{vol}(\mathbb B^n).
$$
Cyclic shifts preserve the trace of the word with $J$, since
$J$ commutes with all the factors and there are an odd number
of one-forms. The nonzero terms correspond to spanning trees,
by linear independence of the exchange forms.

For a tree $T$ of point degrees $d_i$ the wedge of the
$n-1$ edge forms $\alpha_{ij}=x_i\,dx_j-x_j\,dx_i$ is
$$
               \pm \prod_i x_i^{d_i-1}\,
                 \iota_E(dx_1\wedge\cdots\wedge dx_n),             \tag{1}
$$
where $E(x)=x$. To see this where all coordinates are nonzero
put $z_i=dx_i/x_i$. Pull out $\prod_i x_i^{d_i}$ and wedge
the differences $z_j-z_i$. The coefficient omitting the root
of the tree is $\pm1$, by orienting away from the root and
ordering parents before children. The wedge annihilates $E$,
so it agrees up to sign with
$\iota_E(z_1\wedge\cdots\wedge z_n)$. This proves (1) everywhere
by continuity.

Every degree is odd since the two ends are complementary.
Write
$$
                 w(T)=\prod_i(d_i-2)!!,\qquad (-1)!!=1.
$$
Each ordered path enters with sign determined by the wedge,
the signed exchanges and $J$. Its absolute contribution equals
$$
  2^{n-1}\operatorname{vol}(S^{n-1})
     \frac{w(T)}{n(n+2)\cdots(n+2m-4)}.
$$
Indeed the exponents in (1) sum to $n-2$. For the spherical
moment take a standard Gaussian vector, whose coordinate
moments give the numerator by integration by parts. Its
direction is uniform and independent of its length. The
moment of order $n-2$ of its length is the displayed denominator,
by radial integration by parts.

Consequently, in each prescribed pattern,
$$
              \left|\sum_{\text{ordered paths}}\pm w(T)\right|
                    =2(n-1)!!(n-2)!.                             \tag{2}
$$
This uses $\operatorname{vol}(S^{n-1})=n\operatorname{vol}(\mathbb B^n)$.

## The two largest possible weights

Write $d_i=1+2s_i$, so $\sum s_i=m-1$. Moving a unit from
a positive $s_j$ to an $s_i\ge s_j$ increases the product by
the factor $(2s_i+1)/(2s_j-1)>1$. Hence
$$
            w(T)\le (n-3)!!,
$$
with equality only on a star. If $T$ is not a star, $m\ge3$
and the maximum is at most $(n-5)!!$ by leaving one unit on
a second point. Applying the first bound in (2) proves both
counting inequalities.

An all-changing star gives a one-change geodesic. Group the
first $2m-2$ steps in consecutive pairs. Each pair returns the
center to its previous status and exchanges the two leaves,
preserving the color. All these leaves are distinct. Append
the last step. Thus when the geodesic is absent, only the
second weight bound is needed in (2), giving the stronger count.

## Equality forces a point sign

For a point sign every changing step uses the designated point.
An ordered star at that point admits exactly two starting sets,
one for each initial status of the center. The initial leaf
statuses must alternate, with the first opposite to the center.
Both choices work and have size $m$, giving equality.

Conversely equality forces every all-changing tree path to use
a star by (2) and the strict weight bound. Take one such path,
with center $p$. We may assume $m\ge3$. At $m=2$ the three
complementary pairs admit eight antipodal signings, exactly the
four point signs and their negatives.

Consider consecutive leaves $i,j$ in the order of steps.
Across those two steps the endpoints $U,V$ differ by exchanging
$i,j$, and have the same color. For any $q$ apart from $i,j,p$
one can perform the same exchange in two steps with center
$q$, using first the leaf whose status differs from that of
$q$ in $U$. The new intermediate vertex must have the color
of $U,V$. Otherwise the resulting all-changing path would use
the tree formed by reattaching $i,j$ at $q$ instead of $p$.
It is not a star since $p,q$ both now have degree at least three.

Thus at the start of such a two-step interval, interchanging
either of its two leaves with any other leaf of opposite status
preserves the color. The same holds at the end by reversal.
In a consecutive triple of steps with leaves $i,j,l$, swap
$i,l$ in the order. Their initial statuses are equal, so the
same starting set still works. The two intermediate vertices
are obtained by swapping $i,l$ at the original intermediate
vertices. At the first of these use the preceding observation
for the interval on $j,l$ starting there. At the second use it
for $i,j$ ending there. Hence both colors are preserved.

These transpositions generate every permutation within the odd
slots and every permutation within the even slots. Take the
starting set with $p$ present by complementation if necessary.
The odd slots are then the initially absent leaves, the even
slots the initially present leaves. Every $m$-set containing $p$
is reached by an even prefix of one of the resulting orders,
by listing the required arrivals and departures first.
All have the same color, proving the claim.

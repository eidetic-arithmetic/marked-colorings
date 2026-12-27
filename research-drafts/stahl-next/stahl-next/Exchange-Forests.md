# One change on a forest of point exchanges

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The geodesic question](Cut-Paths.md#relation-to-instability-in-consensus) ·
[Balanced face parity](Face-Path-Parity.md#the-parity-law-on-the-full-hypersimplex)

## The forest theorem

Color the $m$-sets of $2m$ points antipodally with two colors,
$m\ge2$. There is a simple Johnson path from some vertex to
its complement with **exactly one color change** whose exchanged
pairs form a forest, with every point of odd degree. Its length
is between $m$ and $2m-2$.

There is also a simple path to a complement changing color at
**every step**, whose exchanged pairs form a spanning tree, again
with all degrees odd.

The forest theorem allows a point to move several times.
The full geodesic question asks that each point move just once.
The distinction appears directly in a nonzero trace integral
below. One particular term detects the geodesic theorem with no
cancellation, while the other terms allow larger trees.

## Reflection in the middle exterior power

Put $n=2m$ and $V=\bigwedge^m\mathbb R^n$ with the orthonormal basis
$e_X$ of increasing wedges. Let $J$ be the Hodge star, so that
$J e_X$ is the signed $e_{\bar X}$ determined by
$e_X\wedge J e_X=e_1\wedge\cdots\wedge e_n$. Let $H$ be diagonal
with the color signs. In particular
$$
                  H^2=1,\qquad HJ=-JH.
$$
On the unit sphere take the reflection $s_x=I-2xx^\top$ and let
$R_x=\bigwedge^m s_x$. Write
$$
        A=R^{-1}dR,\qquad
        C=\tfrac12(A+HAH),\qquad B=\tfrac12(A-HAH).
$$
Matrix multiplication of forms uses exterior products. Each of
these forms commutes with $J$, since $R$ anticommutes with $J$
by orientation reversal. The entries of $C$ follow same-color
steps and those of $B$ follow changes.

Explicitly, let $L_{ij}$ act on a wedge by applying
$E_{ij}-E_{ji}$ in each slot separately and adding the results,
where $E_{ij}$ are matrix units. For $i<j$ put
$\alpha_{ij}=x_i\,dx_j-x_j\,dx_i$. Then
$$
    A=2\sum_{i<j} L_{ij}\alpha_{ij},\qquad
    dA=4\sum_{i<j} L_{ij}\,dx_i\wedge dx_j.                    \tag{1}
$$
Indeed $s_x^{-1}ds_x=2(x\,dx^\top-dx\,x^\top)$ on the sphere.
The matrix $L_{ij}$ acts by the signed exchange of $i,j$ when
exactly one lies in the set and is zero otherwise. Use (1) also
to extend the forms to the ball.

On the sphere $dA=-A^2$ by differentiation of $R^{-1}dR$.
The two parts with respect to $H$ give
$$
               dC=-C^2-B^2,\qquad dB=-CB-BC.                    \tag{2}
$$

## A winding identity

Use the boundary orientation of the sphere and write
$$
                 W(U)=\int_{S^{n-1}}\operatorname{tr}(J U^{n-1}).
$$
We have the exact identities
$$
       W(B)=4^{1-m} W(A),\qquad
       |W(A)|=4^m n!\operatorname{vol}(\mathbb B^n).             \tag{3}
$$

Here is a proof by Stokes' theorem. Given a smooth path of
matrix one-forms $U_t$ commuting with $J$, the integral
$$
   \int dt\int_{S^{n-1}}\operatorname{tr}
       \big(J\dot U_t (dU_t+U_t^2)^{m-1}\big)                    \tag{4}
$$
depends only on its endpoints. In fact on the sphere times
the parameter interval take $\mathcal F=dU+U^2$ with the total
differential. The form $\operatorname{tr}(J\mathcal F^m)$ is
closed, since $d\mathcal F=\mathcal F U-U\mathcal F$ and the
trace is graded cyclic. Its integral, with the parameter first,
is $m$ times (4) by taking the terms containing $dt$.
Interpolate two paths with the same endpoints over a square
and apply Stokes to this same closed form. The sides where the
path endpoints are held fixed give zero. This also permits
piecewise smooth paths by subdivision.

Compare the path $C+tB$, $-1\le t\le1$, with the path from
$HAH$ to zero and then to $A$ by straight segments. By (2) the
first path has $dU_t+U_t^2=(t^2-1)B^2$. A segment from zero to
$A$ has $dU_t+U_t^2=(t^2-t)A^2$, and similarly for $HAH$.
Since $W(HAH)=-W(A)$, we obtain
$$
       W(B)\int_{-1}^1(t^2-1)^{m-1}dt
            =2W(A)\int_0^1(t^2-t)^{m-1}dt.
$$
Changing variables gives the first identity of (3).

For the second, use $A^2=-dA$ on the sphere and then Stokes
with the extension (1). Thus
$$
             W(A)=(-1)^{m-1}\int_{\mathbb B^n}
                         \operatorname{tr}\big(J(dA)^m\big).
$$
Only ordered perfect matchings contribute, by the differentials.
Each has $2^m$ contributing initial transversals. The sign is the
same for every matching and transversal. Indeed any two such
choices are related by relabeling the points. The determinant
sign on the volume form cancels the determinant sign on $J$,
and exchanging the two labels in a pair changes the signs of
both $L_{ij}$ and $dx_i\wedge dx_j$. Every coefficient therefore
has the same sign and absolute value $4^m$. There are
$n!/2^m$ ordered matchings, giving (3).

## Reading a forest from a nonzero term

By (2) and (3),
$$
      0\ne W(B)=(-1)^{m-1}\int_{S^{n-1}}
           \operatorname{tr}\big(J B(dC+C^2)^{m-1}\big).        \tag{5}
$$
A contributing term is a sequence of Johnson steps with one
change, and $J$ in the trace forces the final set to be the
complement of the initial set. Every point thus moves an odd
number of times.

To check the forest condition, consider any nonzero term made
from the matrices $C,B,dC,dB$ with $J$ closing the trace.
A one-form step carries $\alpha_{ij}$ and a two-form step carries
$dx_i\wedge dx_j$, up to constants and signs. At a point with
nonzero exterior product and all $x_i\ne0$, write
$z_i=dx_i/x_i$. Such a point exists by openness. Removing
nonzero factors gives $z_j-z_i$ at a one-form step and
$z_i\wedge z_j$ at a two-form step.

Consequently the edges at one-form steps form a forest on the
$n$ points. Any cycle, including two copies of an edge, would
give linearly dependent differences. Mark both endpoints at each
two-form step. There is at most one mark in each component,
including the isolated points. Indeed two marks there give a
linear dependence by summing differences along the path between
them. The two-form steps therefore join disjoint pairs of
components, still giving a forest. In particular a vertex of the
Johnson path cannot recur, since any nonempty subforest has a
point of degree one.

If any contributing term in (5) uses $dC$, its length is at
most $2m-2$. For the remaining term graded cyclicity, commutation
with $J$, and (2) give
$$
  2\operatorname{tr}(J B C^{2m-2})
     =\operatorname{tr}\big(J(BC+CB)C^{2m-3}\big)
     =-\operatorname{tr}(J(dB)C^{2m-3}).
$$
The last expression uses $2m-2$ steps, so the same argument
finishes the one-change assertion. Applying the forest argument
to $W(B)$ itself gives $n-1$ changing steps, hence a spanning tree.

## The matching term

Inside the common factor in (5), the term using only $dC$
from every factor is
$$
        \int_{S^{n-1}}\operatorname{tr}\big(J B(dC)^{m-1}\big)
            =\int_{\mathbb B^n}\operatorname{tr}
                                \big(J(dB)(dC)^{m-1}\big).
$$
The same matching calculation as in (3) counts the ordered
matchings and initial transversals where the last step changes
color and all previous steps preserve it. Each contributes the
same signed $4^m\operatorname{vol}(\mathbb B^n)$. A one-change geodesic can
start just after its change and follow the original suffix,
then the complemented prefix through the change. This puts
the change last, so nonvanishing of this term is exactly
the remaining geodesic question.

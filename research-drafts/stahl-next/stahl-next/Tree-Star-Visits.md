# A positive projection at an alternating point

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The incidence forest](Tree-Visits.md#the-incidence-forest) ·
[Uniform geodesics](Tree-Retractions.md#a-uniform-projection-to-geodesics) ·
[What a star visits](Tree-Errors.md#what-the-stars-count)

## The law on actual sets

Take $n=2m\ge4$, $l=n-1$ and the normalized signed tree
measure $\mu$ on ordered paths of $l$ exchanges to a
complement. Fix a point $p$. Write $\nu_p$ for the ordinary
uniform measure on ordered star paths centered at $p$.
There are $2l!$ of these, one for each ordering of the
other points and initial status of $p$.

Observe an odd number $r=2k+1$ of cyclically specified visits
including time zero. Write $S$ for their times and include
the gap from the last one to time $l$. Use $A_p(S)$ for the
event that membership of $p$ alternates on the observed
visits, including the closing step to the complement of
the first. Then for **any real function $f$ of the actual
sets at the observed visits**,
$$
  \mathbb E_\mu [\mathbf 1_{A_p(S)} f]
      =
  \begin{cases}
    c_k\,\mathbb E_{\nu_p} f &\text{if every gap is odd},\\
    0 &\text{otherwise},
  \end{cases}
 \qquad
 c_k=\frac{(2k-1)!!}{n(n+2)\cdots(n+2k-2)} .                    \tag{1}
$$
Here $c_0=1$. The result holds also at any cyclic starting
time by rotating and complementing the visits passed over.
In particular this signed restriction is a **positive
measure on the observed sets**, and its conditional law
when nonzero agrees with the corresponding star law.

The same result holds if all point degrees in the original
tree are prescribed to be $1+2s_i$, where $s_i\ge0$ and
$\sum_i s_i=m-1$. The total signed mass of that degree
class is positive. For the measure normalized in the class
replace $c_k$ by
$$
                     \frac{\binom{s_p}k}{\binom{m-1}k}.         \tag{2}
$$
In particular the projection is positive even under this
much finer conditioning.

## Proof by evaluation at a pole

Use the [reflection forms](Exchange-Forests.md#reflection-in-the-middle-exterior-power).
Instead of integrating immediately, take the coefficient
of the oriented sphere area form at $x$ on the unit sphere
in the trace $\operatorname{tr}(JA^l)$. Divide by the
constant unrestricted coefficient, which is nonzero.
Indeed the unrestricted form is invariant under rotations,
by equivariance of the reflection and commutation of $J$
with orientation-preserving orthogonal transformations.
Its integral is nonzero by the
[winding identity](Exchange-Forests.md#a-winding-identity).

For each possible observed tuple satisfying $A_p(S)$, the
symmetric differences of the sets at consecutive visits
all contain $p$. In the [incidence graph](Tree-Visits.md#the-incidence-forest)
all gap vertices thus belong to one component, as do all
point vertices by complementation. A nonzero coefficient
requires a tree and at most one long gap. In fact there
are **no** long gaps, since the component count is one
plus the number of long gaps. Thus every gap is odd.
No other point can occur twice in the differences, since
it would form a four-cycle with $p$. The point degrees
in this incidence graph are $r$ at $p$ and one elsewhere.

By the same incidence calculation the normalized coefficient
of the prescribed visits is a constant times $x_p^{2k}$
on the sphere. This includes the zero possibility. To obtain
the constant, evaluate at $x=e_p$. Only exchanges involving
$p$ survive, by $\alpha_{ij}=x_i\,dx_j-x_j\,dx_i$. Thus
only stars centered at $p$ remain. Their contributions are
all equal, since relabeling the leaves preserves normalized
weight and complementing the initial set preserves it as
well. The determinant sign of any relabeling cancels between
the Hodge star and the orientation of the sphere. For
complementation use conjugation by $J$, which commutes with
the individual exchanges. This gives the **uniform** law
$\nu_p$ at the pole. When all gaps are odd every such star
satisfies the alternation test.

Consequently the normalized coefficient for the test in (1)
at **every** point of the sphere is $x_p^{2k}\mathbb E_{\nu_p} f$
in the odd-gap case and zero otherwise. Integrating gives
(1) by the [spherical moment formula](Tree-Path-Counts.md#the-signed-weight-of-a-tree).

For the degree refinement use $z_i=x_i^2$. Before integration
each tree contributes a signed constant times
$\prod_i z_i^{s_i}$ by the tree wedge formula. These
homogeneous polynomials have degree $m-1$, and their sum
is $(\sum_i z_i)^{m-1}$ since it is one on the simplex.
Thus every degree class has positive total coefficient,
and remains positive after integration. In the odd-gap
case the test gives the homogeneous polynomial
$$
                z_p^k\left(\sum_i z_i\right)^{m-1-k}
                            \mathbb E_{\nu_p} f .
$$
The ratio of the corresponding multinomial coefficients
is (2). The common integral of the monomial cancels within
a degree class. This proves both assertions.

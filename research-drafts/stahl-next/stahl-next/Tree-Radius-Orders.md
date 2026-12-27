# Radius order changes the degree on one matching

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Degree on all geodesics](Tree-Moment-Degree.md#the-degree) ·
[The moment theorem](Tree-Blaschke.md#a-moment-theorem-on-actual-geodesics)

## The answer on four pairs

Keep a single matching, put $m=k+1$ and use the
[sum of point products](Tree-Blaschke.md#forcing-one-jump-at-every-point).
Use the constant phases $\beta_p=\gamma_p=1$ in the
[geodesic degree](Tree-Moment-Degree.md#the-degree).

The signed degree on the matching depends on the relative
order of the point radii. For four pairs the following table
gives absolute degrees. The word lists the matched pair
containing each point, in decreasing order of radius.
$$
 \begin{array}{c|r}
       00112233&784\\
       01230123&688\\
       01233210&688
 \end{array}
$$
The signed average up to overall orientation is $720$ over
the 105 matchings. Already on five pairs the two interleaved
patterns in this example have distinct degrees.
$$
 \begin{array}{c|r}
       0011223344&62720\\
       0123401234&29120\\
       0123443210&29760
 \end{array}
$$

## A finite determinant formula

Number the pairs $0,\ldots,k$, with point one in pair zero.
Write $e_i$ for the standard row of length $k$ at $i\ne0$
and put $e_0=0$. Take any tree on the pairs. Orient the
edges arbitrarily and label each arrow by one of the two
points of its **head**. Order the arrows by decreasing radius
of the label, breaking ties arbitrarily. In this order let
$x_i$ be the tail pair, $y_i$ the head pair for $1\le i\le k$.

Form the two row matrices
$$
 \begin{aligned}
    D_i &= e_{y_i}-e_{x_i},\\
    R_i &= e_{y_i}+2(k-i+1)e_{x_i}
                         +2\sum_{q<i} e_{x_q}.
 \end{aligned}                                                   \tag{1}
$$
If $o_E$ is the outdegree of pair $E$ and $s_p$ the multiplicity
of label $p$, then the degree up to a common sign is
$$
              \sum \det D\,\det R\,
                 \prod_E o_E!\ \prod_p (2s_p-1)!! .              \tag{2}
$$
The sum includes all trees, orientations and labels.

### Why the degree can be computed on a torus

For each matched pair choose one fixed point, using point
one for pair zero. Write $t_E$ for the time this point
enters, now taken modulo **two**. Put $t_0=0$. The other
times run over a $k$-torus. The two phases of points in
pair $E$ are $-i e^{-\pi i t_E}$ and its negative, and
$z_E=e^{-2\pi i t_E}$. On this torus use domain order by
pair number, with the weights following the times. This gives
the same signed count as chronological ordering, since its
permutation sign occurs on the incidence determinant as well.

The positive weight orthants of the labeled trees, with
the multiplicities and incidence signs in (2), form a cycle
after allowing zero weights. Indeed a codimension-one face
has an arrow deleted, leaving two components $A,B$. In its
completions by a new arrow $E\to F$ with label $p$, the
multiplier on the factorials is $(o_E+1)(2s_p+1)$ using
the remaining degrees. For arrows from $A$ to $B$ it sums to
$(2|A|-1)(4|B|-2)$, unchanged in the reverse direction. The
incidence determinant has opposite signs in these two cases
when the new column is last. The maps on the face agree.
This proves the cancellation, including after taking
products with the torus. A bounded target term $T$ may be
removed by proper homotopy. Here one uses compatibility
through equal times. Equivalently, the calculation below can
be taken with $T=0$ throughout.

For the computation split the radii by giving each possible
labeled directed arrow its own radius, arbitrarily close to
the radius of its point label. Do this consistently across
all the trees. Take the radii distinct and keep strict order
between distinct labels. This is again a proper homotopy.
In fact if a bounded image admitted unbounded weights,
divide those weights by their sum, pass to limits and group
equal nodes $a_p z_E$ using the radii at the limit. Equals
are possible only at a common point label, with the same
coefficient phase $c_p$. Their normalized weights cannot
all cancel. The distinct grouped columns of positive
powers through $k$ are linearly independent, a contradiction.

For clarity, invariance of this signed count follows also
by integrating a smooth compactly supported top form of
integral one on the target. Properness and cancellation
of the faces give invariance by Stokes, both under homotopy
and under replacement of the form by one of the same integral.
Near a common regular value avoiding the boundary images,
change of variables gives exactly the signed count.

### The phase winding

Write $w_i$ for the product of the split radius of arrow $i$
and $z_{x_i}$. Use target $(0,\ldots,0,1)\in\mathbb C^k$.
The Vandermonde system in the positive weights $\lambda_i$
becomes, with $p_i$ the label of arrow $i$,
$$
             c_{p_i}\lambda_i
               =\frac{1}{w_i\prod_{q\ne i}(w_i-w_q)}.
$$
This is the leading coefficient identity in Lagrange
interpolation. The right sides are bounded and bounded
away from zero since the split radii are distinct.

Thus on this tree the signed count up to a common sign
is the degree on the torus of the $k$ phases of
$$
                      c_{p_i}w_i\prod_{q\ne i}(w_i-w_q).          \tag{3}
$$
Indeed at a solution, multiplying the original residual
by the inverse Vandermonde matrix and then by invertible
complex diagonal matrices preserves the real orientation.
In the resulting equations
$\lambda_i c_{p_i}w_i\prod_{q\ne i}(w_i-w_q)=1$
the positive radii are fixed uniquely and transversely by
the absolute values. This leaves just the phase degree,
with a fixed coordinate permutation sign. The same argument
works if the target requires a small generic perturbation for
regularity. All inverse coordinates stay nonzero on the
compact torus, so the new phase map is homotopic to (3).

Each difference in (3) can be deformed to its larger term
including its sign. In the winding of row $i$, later arrows
then contribute $w_i$ and earlier arrows contribute their
own nodes. The phase $c_{p_i}$ has one turn in the negative
direction of its head variable, and each node has two turns
in the negative direction of its tail variable. Thus the
winding matrix is $-R$. The degree is its determinant, which
proves (2).

If the tie-breaking order is changed, the two affected rows
with common head have difference parallel to the difference
of their tails. Swapping their ranks in (1), but keeping
their row identities, adds the same multiple of that tail
difference to both rows, leaving the determinant unchanged.

## Replay

Run `python3 -B tree_radius_orders.py`. The
[integer replay](tree_radius_orders.py) groups arrows by the
ordered head labels. For each resulting head word it sums
over every tail word. The incidence determinant automatically
excludes loops, cycles and disconnected choices. Divide by
the factorial of each label multiplicity to remove the
temporary order within a tie. The script checks the tables
and computes the signed average over all four-pair matchings.

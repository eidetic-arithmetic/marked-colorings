# Point degrees as a change of measure

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Disjoint assignments](Tree-Pfaffians.md#the-allocation-theorem) ·
[Projection to geodesics](Tree-Retractions.md#a-uniform-projection-to-geodesics) ·
[Alternation through a fixed point](Tree-Star-Visits.md#the-law-on-actual-sets)

## A positive distribution on the actual paths

Put $n=2m\ge4$, $k=m-1$, $l=2k+1$. Use the
[normalized signed measure](Tree-Retractions.md#a-uniform-projection-to-geodesics)
$\mu$ on ordered tree paths. For a point $p$, use its membership
sign $\phi_p$ and write $Q_p$ for the
[skew matrix on the exchanges](Tree-Pfaffians.md#a-pfaffian-identity-for-labeled-vertices)
given by that sign. Use $\mathcal P(Q)=(-1)^k\operatorname{Pf}Q^{\hat0}$
for matrices killing the all-ones vector. Given positive $z_p$
summing to one, write $Q_z=\sum_p z_p Q_p$.

**The measure $\mathcal P(Q_z)\,\mu$ is positive on every path.**
It is exactly this probability law.

1. Make $k$ independent draws of points with probabilities $z_p$
   and let $s_p$ be their multiplicities.
2. Choose a uniform labeled tree with degrees $1+2s_p$.
3. Order its edges uniformly, and choose uniformly between the
   two possible initial sets.

In particular, for any antipodal unit-vector labeling $v$ of the
middle sets, the corresponding matrix $Q(v)$ satisfies
$$
  \mathbb E_z\frac{\mathcal P(Q_z+tQ(v))}{\mathcal P(Q_z)}
                         =(1+t)^k .                              \tag{1}
$$
This is an ordinary probability expectation. The integrand can
have either sign. The change of measure itself also works with
some $z_p=0$, by continuity. The ratio formula is asserted for
positive probabilities.

## Splitting the form at every point

Let $E_p$ be the exchanges incident to $p$ in a fixed tree path.
The map given by restricting the time coordinates
$$
  \mathbb R^l/\langle\mathbf1\rangle
           \longrightarrow
     \bigoplus_p \mathbb R^{E_p}/\langle\mathbf1\rangle            \tag{2}
$$
is an isomorphism. Indeed a value constant on every $E_p$ is
constant on all edges by connectivity. The target has dimension
$\sum_p(|E_p|-1)=l-1$.

The matrix $Q_p$ comes from its own summand in (2). It vanishes
off $E_p$ and kills the constants there. In chronological order
the changes of $\phi_p$ at those steps alternate between $2$
and $-2$. Any principal Pfaffian deleting one of these indices
in that summand has absolute value $4^{s_p}$, where
$s_p=(|E_p|-1)/2$. Indeed the changes factor out and the skew
matrix of ones above the diagonal has Pfaffian one. In particular
the summand has full rank on the quotient.

The integer version of (2) is still an isomorphism. Given local
coordinates modulo constants, root the point tree and set
representatives at the root. At each child add a common integer
to its local coordinates to agree on the edge to its parent.
Thus the absolute determinant in the integral quotient bases
is one. It follows that on this particular path $P$,
$$
       \mathcal P(Q_z)=\epsilon(P)\,4^k\prod_p z_p^{s_p},
                     \qquad \epsilon(P)\in\{-1,1\}.              \tag{3}
$$

## Agreement of the two signs

There are
$$
                   2l!\,\frac{(2k)!}{\prod_p(2s_p)!}
$$
ordered tree paths of a given degree vector, by Prüfer words.
Indeed for any edge order the initial memberships of the two
endpoints of each edge must differ after the earlier toggles.
These equations on a tree give exactly two choices, complementary
to each other. Each has size $m$ since the process preserves size
and ends at the complement.

The [tree weight calculation](Tree-Path-Counts.md#the-signed-weight-of-a-tree)
and winding normalization give absolute signed mass
$$
          |\mu(P)|=\frac{\prod_p(2s_p-1)!!}{4^k\,2l!(2k-1)!!}.
$$
Consequently the sum of the absolute contributions from this
degree vector to $\mathbb E_\mu\mathcal P(Q_z)$ is exactly
$$
               \frac{k!}{\prod_p s_p!}\prod_p z_p^{s_p}.
$$
These sum to one. But the signed sum is also one, by the
[Pfaffian identity](Tree-Pfaffians.md#extracting-simultaneous-assignments).
Thus $\epsilon(P)$ agrees with the sign of $\mu(P)$ path by
path. This proves all the sampling assertions. Applying the
same identity to the direct sum of the point features and
$\sqrt{t}\,v$ proves (1) first for $t\ge0$, then as a polynomial.

## The signed geodesic marginal at fixed degrees

For comparison, condition the original **signed** measure $\mu$
on one fixed degree vector $1+2s_p$. Its total before normalization
is positive by the [homogeneous coefficient calculation
at fixed degrees](Tree-Star-Visits.md#proof-by-evaluation-at-a-pole).
Here the positive quantity is the sum of the signed weights
themselves, before multiplying by the Pfaffian.

As in the [uniform projection](Tree-Retractions.md#a-uniform-projection-to-geodesics)
read the even visits and then the complement. Each particular
ordered geodesic with last exchanged pair $\{i,j\}$ has
conditional mass
$$
                        \frac{m(s_i+s_j)}{k\,n!}.                 \tag{4}
$$
All other projected sequences have mass zero. Equivalently,
choose a point with probabilities $s_p/k$, then a uniform
geodesic conditioned to exchange that point last.

Indeed both local sign cancellations in the projection proof
preserve every degree. All lifts of a geodesic have the same
positive sign. In the tree on its $m$ matching edges, root at
the final pair $R$ and direct the arrows toward it. The number
of arrows entering a pair $B$ must be $q_B=\sum_{p\in B}s_p$,
since each use as a center increases degree by two. The number
of lifts of the prescribed degrees is therefore
$$
         \frac{(m-2)!}{\prod_B(q_B-[B=R])!}
             \prod_B\frac{q_B!}{\prod_{p\in B}s_p!}
                =\frac{(m-2)!\,q_R}{\prod_p s_p!}.
$$
The first factor counts the Prüfer words, and the second
assigns the incoming arrows to points of the pairs. Both
sides are read as zero for $q_R=0$. Since a uniform last
pair has expected $q_R=k/m$, this proves (4).

## Contracting the assignments

Fix nonnegative point quotas $r_p$ with $\sum_p r_p=k-b$,
and take one arbitrary antipodal sign $h$ with quota $b$.
There is a single tree path of degrees $1+2s_p$ with
$s_p\ge r_p$ having the following property.

Distinguish any exchange $e$. One can leave $2b+1$ edges
uncontracted, including $e$, and contract the other edges
of the point tree, so that

* every uncontracted exchange except possibly $e$ changes $h$,
* each vertex of the quotient tree, corresponding to a component
  $C$ of the contracted edges, has degree
  $$
                      1+2\sum_{p\in C}(s_p-r_p).                 \tag{5}
  $$

This follows from the [allocation theorem](Tree-Pfaffians.md#the-allocation-theorem).
Keep $e$ and all the edges assigned to $h$. Every contracted
edge is assigned to one of its endpoints. In a component $C$
there are thus $|C|-1=2\sum_{p\in C}r_p$ contracted edges.
Subtract twice their number from the sum of the original
degrees to obtain (5).

There is a stronger local description. In the contracted
forest, removing point $p$ from its component leaves **exactly
$2r_p$ branches of odd size**. Indeed a branch with $u$ points
receives assignments of its $u-1$ internal edges and possibly
the edge back to $p$. Its total must be even, so the latter
edge is assigned to $p$ exactly when $u$ is odd. Conversely
each component has odd size by the count of its edges. Thus
for a forest of odd components with the stated branch counts,
the same parity rule gives the unique assignment meeting the
point quotas.

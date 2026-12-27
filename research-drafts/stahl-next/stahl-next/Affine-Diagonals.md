# Arbitrary parity tests for checkerboard squares

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Take the [antipodal path problem](monochromatic-steps.md#a-path-problem)
in dimension $m=2n+1$ with checkerboard signing $h(x)=\prod_i x_i$.
Fix any partition of the directions into parts of sizes $n,n+1$.
For each pair $e$ crossing this partition suppose a sign $\sigma_e$
and an odd set $T_e$ of directions outside $e$ are given. On each
parallel square require that the diagonal with sign
$$
                      \sigma_e\prod_{i\in T_e}x_i
$$
be available. Both diagonals may be available. Within either part
the choices may be arbitrary. Then a positive route uses $m-1$
directions. Its pairs all cross the partition and can be chosen
independently of all the $\sigma_e$.

Thus in the checkerboard case, a palette saving cannot admit even
one such family of choices among its short diagonals. This extends
the [one-coordinate argument](Single-Coordinate-Diagonals.md)
to every affine Boolean choice respecting antipodes.

## A matching lemma

On a ground set $D$ partitioned as above, prescribe for every
crossing pair $e$ any even set $S_e$ containing $e$. There is a
matching $M$ of crossing pairs covering all but one point such
that the only $A\subseteq M$ satisfying
$$
    \sum_{e\in A} S_e=0,\qquad
    [e\in A] V_{ef}=[f\in A]V_{fe}\quad(e,f\in M),
    \qquad V_{ef}=|S_e\cap f|\bmod 2
$$
is empty. Here sets are binary indicator vectors.

### What an obstruction uses

On any partial matching draw an arrow $e\to f$ for $V_{ef}=1$.
Take connected components using only mutual arrows. The symmetry
condition forces $A$ to be a union of these components. Any
component containing the tail of a one-way arrow is excluded.

Moreover, on a completed matching with unused point $z$, no
selected row $S_e$ can contain $z$. Indeed the zero sum of the
rows gives $\sum_{f\in A}V_{fe}=0$ for every $e$. By symmetry
each $e\in A$ therefore has even outdegree in the whole matching.
Since $|S_e|$ is even, the assertion follows.

For a partial matching let $R$ be the remaining points. Discard
from consideration any component containing the tail of a one-way
arrow or any row containing $R$. These exclusions persist under
extension, even if the component later merges with others. The
arrow remains one-way and the final unused point belongs to $R$.

### Building the matching

Among the components still under consideration call a component
fixed if all its rows avoid $R$. It cannot change further. Its
rows send no arrows to any future pair, so there can be no new
mutual edge or outgoing one-way arrow there. Maintain two properties.

1. At most one component still under consideration is not fixed.
2. The sums of the rows within the fixed components, one sum per
   component, are linearly independent.

Both hold initially. While $|R|\ge3$, add one crossing pair
$f=\{b,c\}$. The complete bipartite graph of available pairs on
$R$ stays connected until the last step, since its parts always
differ in size by one. Thus $f$ can cross any nontrivial cut of $R$.
If there is no component as in the first property, choose the pair
arbitrarily. Otherwise denote that component by $C$ and let
$$
                      U=R\cap\bigcup_{e\in C} S_e.
$$
If $U\ne R$, choose $f$ across the cut $U,R\setminus U$ with
$b\in U$, and take a row $S_e$ in $C$ containing $b$. If $U=R$,
take a row $S_e$ in $C$ meeting $R$ and choose $f$ across the cut
$R\cap S_e,R\setminus S_e$ with $b\in S_e$. This cut is nontrivial
because $C$ was not discarded.

There is now an arrow $e\to f$, so $C$ either merges with $f$ or
is discarded. Hence every component still under consideration
apart from the previously fixed ones must contain $f$, proving
the first property.

If a new fixed component arises, it consists of $f$ alone or of
$f$ merged with $C$. In the latter case $U=R$ was impossible,
since some remaining point would still occur in an old row of
$C$. Therefore in either case the sum of the new component has
entry one at $c$. Only $S_f$ contributes there. The old fixed
sums vanish there, proving the second property.

At $|R|=1$ every component still under consideration is fixed,
since even one row meeting $R$ would contain $R$. Their independent
sums exclude every nonempty $A$ as required.

## Choosing the route

Apply the matching lemma with $S_e=D\setminus T_e$. On the positive
vertices the two products for $S_e,T_e$ agree. Also
$|S_e\cap f|\equiv |T_e\cap f|\pmod 2$ for every pair $f$.
Use the [order theorem](Affine-Orders.md#application-to-checkerboard-diagonals)
with arbitrary positive initial vertex. Its dual tests are indexed
by $A\subseteq M$ satisfying exactly the symmetry condition above
and having $\sum_{e\in A} S_e$ equal to zero or the all-ones vector.
Indeed complementing each set preserves this dichotomy. The second
value is impossible because $m$ is odd and each $S_e$ is even.
The matching lemma leaves only the empty test. Thus the initial
vertex and a total order of the chosen pairs can satisfy all
diagonal requirements, proving the theorem.

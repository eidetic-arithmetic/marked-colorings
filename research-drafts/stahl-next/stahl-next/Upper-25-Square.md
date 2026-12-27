# One exceptional face of the six-cube

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A matching with a marked pair

Pair twelve ordinary points and distinguish one of them, $u$. Add
a point $v$ carrying one mark. On the five-sets containing at most
one point per pair, impose demand one, increased to two on sets
containing $v$ and missing $u$. Disjoint sites require disjoint
palettes. Then **at least six names are necessary**. The same holds
without the exceptional pair $uv$, as in the
[one-mark price](square-cube.md#the-price-with-one-marked-point).

Assume five suffice. Choose one name on each ordinary site. As in
the matching proof, the six-cube has vertices given by choices of
one endpoint per pair and edges given by ordinary sites. The name
sets on the edges incident to antipodal vertices are disjoint.
A square fixes four choices, so the four opposite choices together
with $v$ give a site missing every edge incident to its vertices.
Hence at most three names occur at these vertices, except on
squares contained in the facet choosing the partner of $u$, where
at most four are allowed.

## Finite check

Label vertices with six bits, using bit 5 equal to one on the
exceptional facet. We may permute and flip bits 0 through 4, and
rename colors.

If at least three names occur at a vertex, take it to be $0$ or
$32$. Use name 0 on the incident edge flipping bit 5, then 1 and
2 on the edges flipping bits 0 and 1. The edge flipping bit 5 at
the antipode must have a fresh name, say 3.

Otherwise each vertex has at most two names, so
[the tree lift](square-cube.md#a-rainbow-vertex-or-a-rainbow-boundary)
gives some square with at least three boundary names. The lift
uses only the two-name bound on vertex stars and the assumption
that every square boundary also uses at most two. The square
uses bits $0,j$ and starts at $x$, with
$(x,j)=(0,1),(32,1)$ or $(0,5)$. In the first two cases the repeated
name can occur either opposite itself or on adjacent edges. Four
different names are possible only at $(32,1)$. For $j=5$, distinguish
the two directions in the opposite case, and the two layers of
the shared corner in the adjacent case. This accounts for the
eleven starts in [the checker](upper25_square.py).

Run `leancap-run python3 -B upper25_square.py` with `python-sat`
(tested with 1.9.dev27). Each edge row has at least one name,
inherited by both of its vertex rows. Square rows inherit all
vertex names. Negative clauses impose the square, antipodal and
where applicable vertex bounds. Units give the indicated starts.
Glucose 4 finds eleven contradictions. MiniSat 2.2 verifies each
added clause by unit propagation on its negation, ignoring deletions
and stopping at contradiction. One case ends on the input alone,
and the replay checked 81,705 additions in total.

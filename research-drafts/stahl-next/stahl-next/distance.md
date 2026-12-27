# The cost of saving one color on four-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

**Proof audit, December 26.** The old preliminary reduction at positive
mass undercounted forced supply. [The corrected reduction](radius-core.md#residue-three)
uses [three savings](Multiple-Loss.md#theorem), then [two](two-savings.md#theorem).
The [marked profile audit](Marked-Radius-Audit.md#original-and-retained-orders)
handles the extended order ranges. At ten the [four-point test](Four-Roles.md#the-two-cases-at-ten-points)
repairs both uses of the [false three-layer bound](six.md#why-three-layers-do-not-suffice).
The sharp numbers below are unchanged.

## Theorem

Let $n\ge8$, $q\ge1$ and let $e_i$ be arbitrary nonnegative
integer weights of sum $W$. At each four-set $S$ require
$4q-3+e(S)$ different names. Disjoint sets must use disjoint
lists. The price is $qn-6+W$. The **minimum total number of
missing incidences** with one fewer name is
$$
 R_4(n)=
 \begin{cases}
 35 & n=8,\\
 30 & n=9,\\
 27 & n\ge10.
 \end{cases}
$$
This is independent of $q$ and of the weights. Repeated losses
at the same set are allowed. In particular, the maximum union of
$n-7$ intersecting families of four-sets has size
$\binom n4-R_4(n)$.

More generally, for every $0\le r<4$ the price $qn-2r+W$
at demand $4q-r+e(S)$ survives **any $R_4(n)-1$ losses**.
Thus the sharp common tolerance over all orders, folds and weights
is **26**. This last statement does not assert sharpness for each
of the other three residues separately.

## Equality examples

Add $q-1$ to every weight and use a full star per resulting unit.
It remains to use $n-7$ names against ordinary demand one.

* On eight points choose one side of each complementary pair in
  the same color. These form an intersecting family.
* On nine points take disjoint groups of size three and five and
  a spare point. Use one color for a strict majority of each group.
  The misses take the spare and respectively one and two points of
  the groups, giving $3\binom52=30$.
* On ten points take three disjoint triples and a spare. Use one
  color for each triple majority. The misses take the spare and
  one point from each triple, giving $3^3=27$. At larger orders
  use a full star at every further point.

## Lower bound

This is a computer-assisted proof. We give the deduction with
links to the component proofs and their exhaustive checks.

Absorb $q-1$ into the marks throughout. Write $W$ for their new
sum and $P(S)$ for the names at $S$. The loss of $n-7+W$
intersecting families is
$$
 D=\sum_{|S|=4}(1+e(S)-|P(S)|)_+.
$$
At eight points each of 35 complementary pairs needs $2+W$
memberships and can receive at most $1+W$. At
[nine](marked-nine.md#theorem), [ten](marked-ten.md#theorem) and
[eleven](two-eleven.md#theorem) the respective lower bounds are
30, 27 and 27 with all marks.

Suppose some palette loses at most 26. Minimize $D$, then
order, then total weight, among palettes on smaller or equal
grounds with weights fitting below the input under an injection.
Fill classes to maximal intersecting families. A class contained
in a star could be removed, consuming a mark there or deleting
the unmarked center. A class with exactly one member off a point
is now the corresponding Hilton–Milner family. Call the others
regular, so they have at least two members off every point.
Break remaining ties by maximizing the number of Hilton–Milner
classes.

1. The [order and mass table](radius-core.md#residue-three) gives
   $12\le n\le20$ and $W\le5$. At zero mass the
   [endpoint deletion](endpoints.md#deleting-the-cheaper-endpoints)
   and [neighborhood bound](neighborhood-price.md#result) give
   $n\le17$. [Losses through a center](center-loss.md#theorem)
   and [recognition of pairs](three-loss.md#theorem) give $W\le2$.
   For two units the [profile audit](Marked-Radius-Audit.md#original-and-retained-orders)
   gives $n\le18$, then the [two-unit exclusion](two-loss.md#theorem)
   gives $W\le1$.
2. Remove the ordinary Hilton–Milner centers and their colors.
   Each had its own center. Each removed class pays at most
   one site in the retained ground. The centers of classes paying
   such a site are independent in the [graph of the exceptions](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers).
   There are at most three of them by the
   [two-color saving bound](two-savings.md#what-this-gives-for-a-single-saving)
   applied there. The remaining loss is therefore **at most 29**.
3. Write $m$ for the retained order. The [lower bound through
   eleven](return-eleven.md#theorem) gives $m\ge12$. The
   [unmarked independent-set estimate](independent-gain.md#theorem)
   and the [extended marked crossing count](Marked-Radius-Audit.md#retained-profiles-with-at-most-29-losses)
   give $m\le13$.
4. At most $j\le W$ Hilton–Milner colors remain, centered at the
   mark when present, with [intact exception](three-loss.md#what-survives-deletion).
   Complete the other $m-7+W-j$ classes to regular families
   on the retained ground. If $j=1$, each such completion can
   [keep a witness disjoint from the center and its exception](retained-catalog.md#a-witness-survives-restriction).
   These enlargements only help the remaining payments.
   This gives precisely the [six targets](retained-catalog.md#how-far-the-large-lists-have-to-reach).
   All six are [impossible](retained-search.md#replay).
   In particular, in the unmarked case at thirteen the six
   regular colors must cover 686 sites. After choosing four
   by largest gain, 445,815,240 prefixes reduce to 1,194 graphs
   after packing odd cycles. None admits the last two colors
   within budget, even without the regularity restriction.

This contradiction proves the lower bound. For the other folds
use [descent by two names](four.md#reduction) repeatedly. It
preserves the allowed loss multiset with clipping and would
produce a base-one saving with the same budget. At eight points
use the complementary pairs directly for every fold. The full
price is attained without losses by the usual Stahl construction
and the extra stars.

## Replay

From this directory run `leancap-run bash replay-distance.sh`
with Python assertions enabled and a C++17 compiler. The
[driver](replay-distance.sh) also accepts one stage at a time.

| Stage | Checks |
|---|---|
| `bounds` | The [basic estimates](four.md#theorem), triangle losses, finite thresholds, pinned marks and neighborhood prices |
| `small` | The unmarked and weighted bounds at nine through eleven |
| `middle` | [Multiple savings](Multiple-Loss.md#theorem), [two savings](two-savings.md#theorem), center and layer counts, [marked audit](Marked-Radius-Audit.md#replay), deletion and return bounds |
| `last` | Regression tests and [all six retained targets](retained-search.md#replay) at twelve and thirteen |

The first three stages took about two hours together in the
full replay and the last about four hours. In the unmarked row
at twelve the unrestricted two-color test leaves six candidates.
All six fail the regular pool test. With one mark and a marked
Hilton–Milner center at thirteen, the two packings account for
$98247+4=98251$ final prefixes. No graph remains.

## Consequences in higher ranks

At residue three the [rank-independent minimum](radius-core.md#proof-and-finite-bounds)
equals $R_4(n)$ at every order $n\ge8$. Every admissible entry
has loss at least $R_4(m)\ge R_4(n)$ on its $m\le n$ points by
the unrestricted theorem. Take zero retained weights on
$\min(n,10)$ points and the equality examples above. Then all
smaller-trace requirements are nonpositive. This also proves
equality of the two finite-order minima [with and without
smaller traces](outside-points.md#finite-order-and-the-leading-coefficient)
for this residue.

Consequently at each fixed rank $k\ge5$, for demand $kq-3+e(S)$
and $qn-7+W$ names the minimum loss is
$$
 27\binom n{k-4}+O_k(n^{k-5}),
$$
uniformly in the input weights and $q$. Even with $q=1$ and
zero marks this counts incidences against demand $k-3$, with
each shortfall counted in full.

# Requiring the witnesses to contain the added points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A stronger source of losses

Use a deep exceptional face $\sigma=(A,B)$ and lists $C$ of
size $d+1$ as in the [dual test](Three-Columns-Dual.md#a-test-on-common-losses).
For any small enlargement $\tau=(A+X,B+Y)$ set
$$
   S_\tau=C\setminus\{f(L): B+Y\subseteq L,\ L\cap(A+X)=\varnothing\},
$$
$$
   T_\tau=C\setminus\{f(L): A+X\subseteq L,\ L\cap(B+Y)=\varnothing\},
$$
using ordinary sites $L$ and their chosen names $f(L)$. As before write $S(X)$ and $T(Y)$
for the losses using just the original requirements $B,A$.
Thus $S(X)\subseteq S_\tau$ and $T(Y)\subseteq T_\tau$.

Here is an alternative to the dual test. Keep condition 1, and
in condition 2 use **$S_\tau,T_\tau$ in place of $S(X),T(Y)$**.
This too suffices for the single-anchor filling. In particular,
on adding a single positive point $x$ there are now two ways
to start. A negative core at $x$ on a name outside $P$ suffices,
and so does a name outside $Q$ that has **no positive witness
through $x$**. The latter can apply when no negative core
contains $x$.

One can also choose monotone intermediate requirements on the
small enlargements, between the original requirements and the
full added sides. Compute the two new losses with those
requirements. This gives the same conclusion, with the same
condition 1 on the original lists.

## Extra anchors

Allow anchors at **all small faces** in the
[chain construction](Three-Columns-Anchors.md#comparing-any-chain-of-anchors).
Here the original deep anchors and $\sigma$ have full
requirements. At the extra anchors one can likewise use full
requirements, even if one side has $k-1$ points. The products
on nonsmall faces still exist. In the small-face proof the only
issue is shrinking a full side to a $(k-2)$-set $U$ to read
$K_i(U)$. Every site avoiding that full side avoids $U$, so
its name is in $K_i(U)$ regardless of the anchor requirement.
The other list avoids the opposite one-mark palette just as
before. The common-size bound, comparison at tight extensions
and both omissions therefore still hold. At a deep face no
extra anchor occurs in a subscript there, so the same
insertion applies. Equivalently these extra chains can be
constructed locally for this test after all the original
choices, keeping the original chains unchanged.

For intermediate requirements use a separate anchor
$\theta_\tau$ on each proper small enlargement. Order the
anchors by inclusion of both underlying faces and requirements,
placing an auxiliary copy before a real anchor in case of
identical data. In particular $\sigma$ precedes all the new
anchors, and at a deep face the original full anchor still
comes last among all applicable anchors. Construct the
additional chains in the same order as before. On deep faces
use the [insertion identity](Three-Columns-Anchors.md#inserting-the-current-face)
with that last original anchor, using its already constructed
single-anchor filling. This identity needs only comparability
with the last anchor, inclusions of permissions and the boundary
identities on the proper enlargements. Thus no new hypothesis
on deep faces is needed. All constructions here take place
strictly above $\sigma$ and can be reversed for its opposite.

## A sum over saturated flags

Construct $g_\tau$ precisely as in the
[dual construction](Three-Columns-Dual.md#the-dual-construction)
with both new losses. The lists grow, and equality of the
filtered lists still confines both sizes as required in 2,
since the losses include the original ones.

Sum over all saturated flags of proper small enlargements
$\Gamma=(\tau_0\lessdot\cdots\lessdot\tau_h=\eta)$, including
singletons. Write $\Theta$ for the flag of their anchors.
Put
$$
      Z=\sum_\Gamma g_{\tau_0}*F_{\Theta}(\eta),\qquad
      H=\sum_{\Gamma:\ \tau_0\gtrdot\sigma} F_{\sigma,\Theta}(\eta).
$$
Both have dimension $d$. The first anchor of $\Theta$
requires the chosen points of $\tau_0$, so opposite signs
in the join cannot clash. The same holds at enlargements
of $\eta$. Write $z=\sum_{\rho\gtrdot\sigma}F_{[\sigma]}(\rho)$.
We obtain
$$
 \partial(Z+H)=z+
   \sum_{\Gamma,\ \rho\gtrdot\eta\ \mathrm{nonsmall}}
        \big( g_{\tau_0}*F_\Theta(\rho)+[\tau_0\gtrdot\sigma]F_{\sigma,\Theta}(\rho)\big).
                                                               \tag{1}
$$
Indeed a small enlargement at the end cancels deletion of the
last index on the lengthened flag. Interior deletions cancel
by the two orders of adding two points. In $Z$, deleting the
first anchor of a nonsingleton flag cancels the corresponding
term of the boundary of $g$ on the shorter flag. When $\tau_0$
immediately enlarges $\sigma$, that boundary contributes
$F_\Theta(\eta)$, canceled by deleting $\sigma$ in $H$.
In $H$ deletion of the first index after $\sigma$ when
internal cancels by the same two orders. At singletons
it leaves $z$.

The [removal of boundary and comparison terms](Three-Columns-Dual.md#removing-the-boundary-and-comparison-terms)
now works without change of the protected sets $P,Q$. Here
are details for the longer subscripts. At a crossing to a
positive site with opposite deficit $b'\ge2$, any horizontal
negative step on a product flag would repeat the positive
label at the first such step. If all horizontal steps are
positive, the first $p+2$ vertices through the $(p+1)$-st
horizontal step avoid the negative side and the last $b'-2$
added points. Thus the product chain vanishes. At all other
crossings (and their reversals) condition 1 gives protection.

Comparison terms at remaining deficits $(2,0),(0,2)$ are
impossible for longer subscripts as well. The two lists
contain the original $p$ names of the tight extension and
at most two further names in total, too few with a comparison
symbol for dimension $p+2+h$ when $h\ge1$. All links are
therefore protected. Ordinary terms are mixed by the same
omission and count as before, using protection at $(0,0)$.
Taking the ordinary part of $Z+H$ and adding mixed fillings
of the two links and the final sum in (1) gives the required
mixed filling.

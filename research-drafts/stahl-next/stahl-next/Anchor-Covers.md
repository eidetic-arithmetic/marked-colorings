# Two covers in the anchored lists

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A weaker hypothesis for changing anchors

Use the setting and notation of the [criterion with varying
ranks](Three-Columns-Anchors.md#a-criterion-with-varying-ranks).
At a deep face $\sigma=(A,B)$ each name on the first list
labels some $(a+1)$-subsets of the free points. Call their
intersection its positive core. Use the $(b+1)$-subsets on
the other list for its negative core.

The criterion still holds with the following relaxation of (1).
Whenever the two lists are the same set $C$ of $d+1$ names it
suffices that there exist **disjoint** $P,Q\subset C$ such that

* the positive cores of names in $P$ cover all $d$ free points,
* the negative cores of names in $Q$ cover all $d$ free points.

A name need not have a core on both sides. The condition is
equivalently a choice of two colors for the names so that
each free point sees a red positive core and a blue negative
core. Unused names can be assigned either color.

## What a cone can preserve

Fix a face with these two covers. Work with the single subscript
$[\sigma]$ on its enlargements. A pure positive enlargement adds
one or more points to $A$ alone. There the positive list is
still $C$ and at least one name of $Q$ has disappeared from
the negative list, because its negative core contains one of
the added points. Thus we have a positive cone point in $Q$.
Likewise a pure negative enlargement has a negative cone point
in $P$.

On such pure enlargements that are small but not deep,
use one of the indicated cones in the original construction.
This only specifies which one-sign ordinary name to use.
The prescription is attached to the subscript $[\sigma]$,
so it imposes no conflicting choices for distinct anchors.
Make choices in reversed pairs.

We also want this cone rule on proper pure enlargements
that are deep, where the actual chains may have been forced
by [the insertion identity](Three-Columns-Anchors.md#inserting-the-current-face).
We can change these locally for the purpose of testing the
boundary at $\sigma$.

Write $F(\rho)=F_{[\sigma]}(\rho)$ at every proper enlargement.
For a deep pure enlargement $\rho$, in increasing dual dimension,
define
$$
 \widetilde F(\rho)=v_\rho*\sum_{\eta\gtrdot\rho}\widetilde F(\eta),
 \qquad
 H(\rho)=v_\rho*\left(F(\rho)+\widetilde F(\rho)
                        +\sum_{\eta\gtrdot\rho}H(\eta)\right),
$$
using its indicated cone point $v_\rho$, with $*$ here denoting
coning over $\mathbb F_2$. Elsewhere put $\widetilde F=F$, $H=0$.
This unchanged region is closed under enlargement.
Both coned inputs are cycles by induction, the boundary rule
and two-step cancellation. Hence
$$
  \partial\widetilde F(\rho)=\sum_{\eta\gtrdot\rho}\widetilde F(\eta),
  \qquad
  \partial H(\rho)=F(\rho)+\widetilde F(\rho)+
                                          \sum_{\eta\gtrdot\rho}H(\eta).
$$
All these modifications use only permitted names. They use
only mixed simplices, containing both signs, by the
[two omissions](Three-Columns-Anchors.md#two-omissions)
at deep faces and their immediate enlargements. Indeed a cone
on a mixed term still has both signs. The modified boundary
$Z=\sum_{\rho\gtrdot\sigma}\widetilde F(\rho)$ therefore differs
from the actual boundary by the boundary of the mixed $d$-chain
$\sum_{\rho\gtrdot\sigma}H(\rho)$. It suffices to give a mixed
filling of $Z$.

## A path between the two facets

No simplex of $Z$ contains all the positive names of $P$.
To see this, trace any contribution back through successively
larger faces. A negative addition at any stage would delete
one of these names from the positive permissions by the cover
property. Along pure positive enlargements the cones remove
only positive names in $Q$ in tracing backwards, so all of
$P$ is still required. Thus the first nonsmall face must be
reached on the positive side alone.

At that face each contributing flag would have to grow only
on the positive side. Indeed if a free point $y$ is ever put
on the negative side of the flag, **every** positive site of
the flag avoids $y$, even those chosen before its addition.
They all contain $A$, so the positive name in $P$ whose core
contains $y$ is unavailable throughout. On a flag growing only
positively the negative side never has a site. The resulting
entirely positive term is excluded by the same flag count as
in the two omissions. Explicitly the flag needs $p+b$ distinct
names, while its first $p+2$ sites avoid $B$ and the last
$b-2$ points added, a deletion of $k-3$ points.

Reversing the argument shows that no simplex of $Z$ contains
all the negative names of $Q$. The signed sphere on $C$ has
dimension $d$, so the $(d-1)$-cycle $Z$ has a $d$-chain filling.
Follow a path of facets from all positive to all negative,
flipping the signs of $Q$ first, the unused names next and
$P$ last, one at a time. Each crossed ridge contains all
positive names of $P$ or all negative names of $Q$. Since
that ridge is absent from $Z$, the two incident facets have
equal coefficients in the filling. The two end coefficients
therefore agree. Adding the whole sphere if necessary makes
both zero.

This gives the desired mixed filling. Adding back the homotopy
sum gives the required chain for $[\sigma]$. The original
insertion identity now handles the other subscripts unchanged,
so the alternating count has the same conclusion as before.

## Consequence at eight units

For $k\ge6$, $n\ge2k+2$, a saving with $W=8$ on three marks
would force a pair of anchors of sizes $k-5,k-6$ whose lists
use all $p+10$ names on both sides and admit no two covers.
Indeed take $h=5$. A deficit three is ruled out by the single
deletion count, and two deficits four by
[the pair deletion lemma](Five-Pair-Deletion.md#pair-deletion-lemma).
Unless the asserted pair exists, the relaxed criterion gives
$p+11$ distinct names. At such a pair deleting any three free
points on the five-set list or any two on the six-set list
leaves at most $p+1$ names, by adjoining the deleted points
and the three marks to the opposite anchor.

# Exchanging a missing filling between faces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A test on three successive levels

Use the [anchored criterion](Three-Columns-Anchors.md#a-criterion-with-varying-ranks)
on three marks. It is possible to handle some of its exceptional
faces by a **simultaneous** choice one level earlier. This applies
in particular to enlargements which lose no name in either list,
where the [dual test](Three-Columns-Through.md#a-stronger-source-of-losses)
has trouble even starting.

Fix $h$ as in the criterion. At a dimension $d\le p+2h-1$
fix a set $C$ of $d+1$ ordinary names and put $t=m-d$.
Call a nonempty signed face **exact** here when it is deep,
$a,b\le h$ and both anchored lists are exactly $C$. Use the
sets of exact faces of sizes $t-1,t,t+1$, taking **one element
per reversal orbit** at each level. Work over $\mathbb F_2$.
Let $D_s$ map the space on the orbits at size $s$ to that at
size $s-1$, by deleting one signed point in every possible way
and keeping just the exact results. There is no space at size
zero. We have $D_tD_{t+1}=0$, since the two intermediate faces
between any nested exact faces are also exact, by monotonicity.

Replace hypothesis (1) in the criterion by the following test
at every $d,C$ for which the middle level is nonempty.
Designate any of the size $t$ orbits as good if they pass
[a single-anchor filling test](Three-Columns-Through.md#a-stronger-source-of-losses)
which works independently of the earlier choices and keeps both
omissions. Require
$$
 \{v:D_tv=0,\ v\text{ vanishes on good orbits}\}
                   \ \subseteq\ \operatorname{im}D_{t+1}.       \tag{1}
$$
With no local tests this just requires vanishing of the homology
at the middle level. The same conclusion as in the anchored
criterion follows.

For example, at $t=1$ form the graph on exact signed singletons
modulo reversal using exact pairs as edges. Mark a vertex if
it occurs in an exact pair with the other singleton not exact.
In a component with a marked vertex any individual coefficient
can be changed by a path to the mark. Thus only components
consisting entirely of good vertices or containing a mark are
needed for (1) at this level.

## The coefficient of a face

Work through the dual dimensions as in the anchored construction.
Before handling dimension $d$, suppose all chains of smaller
dual dimension have been constructed. At a size $t$ exact
face $\sigma$ the required boundary for the subscript $[\sigma]$
is a mixed $(d-1)$-cycle on the signed sphere on $C$.
Choose any $d$-chain $G_\sigma$ on this sphere filling it.
Let $v_\sigma$ be the sum of its coefficients on the two pure
facets. It is independent of the filling since the only nonzero
top cycle is the whole sphere. It vanishes exactly when a mixed
filling exists. Thus the entries are defined on reversal orbits
and vanish at good orbits.

We claim $D_tv=0$. Consider an exact face $\psi$ at size $t-1$.
Both its deficits are at least four by the
[single deletion count](Three-Columns-Anchors.md#a-criterion-with-varying-ranks),
since here it has $d+1$ free points and $d+1$ names in each list.
Every immediate enlargement $\sigma$ is therefore deep.
Its two anchored lists are subsets of $C$. If it is not exact
take a mixed filling $G_\sigma$ for $[\sigma]$ by the ordinary
construction. Otherwise use the arbitrary filling just described.

Apply the [insertion identity](Three-Columns-Anchors.md#inserting-the-current-face)
temporarily, using $G_\sigma$ at all these faces. In particular
$$
    F_{[\psi]}(\sigma)=G_\sigma+
               \sum_{\eta\gtrdot\sigma}F_{[\psi,\sigma]}(\eta).
$$
The sum on the right is mixed by the omissions. The sum of
the left sides over $\sigma\gtrdot\psi$ is a $d$-cycle on the
signed sphere on $C$, by the boundary identity and two-step
cancellation. The coefficients of its two pure facets agree.
Thus the incident entries of $v$ sum to zero. Since $\psi$
is nonempty no immediate enlargement and its reverse both
contain $\psi$. This proves the claim on the orbit spaces.

## Changing a chain without changing its boundary

At an exact face $\tau$ of size $t+1$ the dual dimension is
$d-1$. Sum all facets on $C$ with at least two positive names
and take the boundary $\Omega$. Every ridge in this boundary
has one positive and $d-1$ negative names. In particular
$\Omega$ is a mixed $(d-1)$-cycle. A filling of it has pure
coefficients summing to one, as witnessed by this very sum
of facets.

Add $\Omega$ to $F_{[\tau]}(\tau)$ and to **every singleton
subscript** at $\tau$. Make the reverse change at the opposite
face. All permissions hold since a smaller anchor only enlarges
the lists. All boundaries are unchanged, including those at
two-index subscripts where the two changes cancel. Equivalently
this is exactly the change propagated by the insertion rule.

At each exact immediate subface this toggles $v_\sigma$.
An exceptional immediate subface for another set of $d+1$ names
cannot be affected, since both its lists contain $C$. Thus on
the orbit spaces the change is precisely the corresponding
column of $D_{t+1}$. By (1) make the changes giving total
effect $v$. Now all the single-anchor fillings in dimension
$d$ can be chosen mixed, with the longer subscripts handled
by insertion as usual. The same operation at later dimensions
preserves the preceding boundary identities, completing the
induction. The final alternating count is unchanged.

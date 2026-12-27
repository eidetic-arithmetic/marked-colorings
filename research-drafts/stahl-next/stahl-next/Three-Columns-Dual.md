# A second family of chains for overlapping covers

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A test on common losses

Use the [anchored criterion](Three-Columns-Anchors.md#a-criterion-with-varying-ranks),
also allowing [variable requirements](Three-Columns-Split.md#variable-anchors).
At a deep face $\sigma=(A,B)$ with equal lists $C$ of size $d+1$,
use $S(X)$ for the negative names lost on adding $X$ positive,
and $T(Y)$ for the positive names lost on adding $Y$ negative.
Thus the permissions at $\tau=(A+X,B+Y)$ for the single anchor
$[\sigma]$ are $+(C\setminus T(Y))$ and $-(C\setminus S(X))$.

The exceptional face can be handled if $C=P\sqcup Q\sqcup J$
satisfies the following two conditions.

1. Every $(a-1)$-set $X$ has $S(X)\cap Q\ne\varnothing$.
   Every $(b-1)$-set $Y$ has $T(Y)\cap P\ne\varnothing$.
2. Consider disjoint $X,Y$ with $|X|\le a-2$, $|Y|\le b-2$,
   $j=|X|+|Y|>0$. Write $S=S(X)$, $T=T(Y)$. **Only** when
   $|S\cap T|=j-1$, forbid the simultaneous inclusions
   $$
           S\setminus T\subseteq P,\qquad
           T\setminus S\subseteq Q,\qquad S\cap T\subseteq J.
   $$

In particular an individual free point need not lie in
the positive core of a name of $P$ or the negative core
of a name of $Q$. The [two covers](Anchor-Covers.md)
and the [conditions for exceptions](Three-Columns-Split.md#allowing-exceptions-to-both-covers)
both imply this test.

## The dual construction

Work over $\mathbb F_2$ with augmented simplicial chains.
For each small $\tau\ge\sigma$ construct a chain $g_\tau$
of dimension $j-1$ with permissions
$$
                   +(S(X)\setminus P),\qquad
                   -(T(Y)\setminus Q).
$$
Use the empty simplex at $\sigma$. Elsewhere prescribe
$$
             \partial g_\tau =
                   \sum_{\sigma\le\eta\lessdot\tau}g_\eta.
$$
This is a cycle by two-step cancellation, and its permissions
are contained in the new ones. If the two lists differ, cone
to a one-sign name. Equality can occur only if $S\cap Q$
and $T\cap P$ are empty, so the size restrictions in 2 hold.
Indeed equality is exactly the three simultaneous inclusions
in 2, and the common list is then $S\cap T$. The sphere on
that many names has dimension $|S\cap T|-1\ne j-2$.
Its reduced homology permits the filling. This includes the
empty sphere, where $j=1$ would violate 2.

Keep all the original chains $F(\tau)=F_{[\sigma]}(\tau)$
on proper enlargements. Form the $d$-chain
$$
            Z=\sum_{\tau>\sigma\ \mathrm{small}} g_\tau * F(\tau).
$$
Here the product is the simplicial join, zero on a shared
vertex. Its boundary obeys the product rule even then, since
the two deletions of a unique shared vertex cancel. Opposite
signs cannot clash across factors. Each ordinary sign permitted
in $g_\tau$ has its opposite unavailable in $F(\tau)$ and all
its enlargements. The comparison symbol in $F$ causes no clash.

Write $z=\sum_{\rho\gtrdot\sigma}F(\rho)$ for the boundary to fill.
By the two opposite boundary rules the internal terms cancel,
leaving
$$
 \partial Z=z+E,\qquad
 E=\sum_{\substack{\sigma<\tau\lessdot\rho\\
                 \tau\ \mathrm{small},\ \rho\ \mathrm{nonsmall}}}
                        g_\tau * F(\rho).
$$
All immediate enlargements of $\sigma$ are small. Both $z$ and
$E$ are ordinary cycles, since $z$ has no comparison symbol
by the [two omissions](Three-Columns-Anchors.md#two-omissions)
and $F$ on nonsmall faces uses only ordinary labels.

## Removing the boundary and comparison terms

Call a simplex protected if it lacks some positive name of $P$
and some negative name of $Q$. Every protected ordinary
$(d-1)$-cycle on $C$ has a mixed $d$-chain filling by the
[sign path](Anchor-Covers.md#a-path-between-the-two-facets).
Every term of $E$ is protected. Indeed suppose $\rho$ first
reaches a positive $k$-set, with opposite deficit $b'$.
If $b'\ge2$ then $F(\rho)=0$. On a flag the first negative
addition would leave that side below size $k$ and repeat
the positive label. An all-positive flag would need $p+b'$
names, while the first $p+2$ avoid the negative side and
the last $b'-2$ added points. These $k-3$ deletions leave
at most $p+1$ names. If $b'\le1$ then at $\rho$ at least
$a-1$ positive and $b-1$ negative points have been added.
Condition 1 gives protection, preserved by joining to $g_\tau$.
The other crossing follows by reversal.

Separate $Z$ into its ordinary part $Z_0$ and the cones to
the two signs of the comparison symbol over ordinary links
$Z_+,Z_-$. Both links are cycles since $\partial Z$ is ordinary.
For a single anchor a comparison term on a small face needs
both deficits at most one. Indeed the two omissions leave
only $(2,0),(0,2)$ to check outside that range. In those
cases the symbol must persist from a tight pair through two
ordinary cones. The full side stays fixed, so the list off
it remains the original $p$ names, all still in the other
list of size at most $p+1$. Two distinct extra names are
impossible. Thus every term of both links is protected by 1.

Finally every term of $Z_0$ is mixed. At a small $\tau$ with
remaining deficits $a',b'$ of positive sum, $F(\tau)$ has no
all-positive ordinary term. For $b'\ge2$ this is the second
omission, and for $b'\le1$ the $p+1$ positive names available
cannot supply $p+a'+b'+1$ vertices. Likewise all-negative
terms are absent. At $a'=b'=0$ condition 1 gives protection
of the joined term, which rules out either pure facet.

Consequently $\partial Z_0=z+E+Z_++Z_-$. Adding to $Z_0$
mixed fillings of the last three cycles gives the desired
mixed filling of $z$. No changes to the chains on proper
enlargements are needed.

## A numerical version

Independently allocate each name to $P,Q,J$ with probabilities
$u,v,w$ summing to one. It suffices that
$$
 \sum_{|X|=a-1}(1-v)^{|S(X)|}
 +\sum_{|Y|=b-1}(1-u)^{|T(Y)|}
 +\sum_{X,Y}u^{|S\setminus T|}v^{|T\setminus S|}w^{j-1}<1,
$$
where the last sum runs only over the pairs in 2 with
$|S\cap T|=j-1$. This follows by the union bound, with
$0^0=1$. In that sum each pair prescribes exactly one
assignment on its union of lost names.

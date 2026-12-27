# Distances after restoring the exterior stars

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[The restoration](Restoring-Exterior-Stars.md#the-restoration-theorem) ·
[The coupled comparison](Deficit-Owners.md#several-roles-at-once) ·
[The exterior edge rule](Exterior-Mark-Propagation.md#the-edge-rule)

## Both endpoints have exact exterior lists

Use the hypotheses and notation of [the restoration theorem](Restoring-Exterior-Stars.md#the-restoration-theorem),
including its sets $K$ and its rarity cutoff $\delta$. Write
$P',W',E'$ for the repaired palettes, their inside parts and
the new excess. An edited vertex is one at which the middle
palette has changed. At every distance the following statements
hold on ordered pairs outside a fraction at most $n^{-D}$.

* If **at least one end is edited**, write $R'(X)$ for the set
  of rare inside errors at $X$ in $P'$. Rarity uses the original
  frequencies. With $s_i=1-2[i\in X\triangle Y]$ we have
  $$
     \boxed{-1\le E'(X,Y)+2\sum_{a\in R'(X)\cap R'(Y)}s_{i(a)}
                                \le4 .}                        \tag{1}
  $$
  In particular $-3\le E'\le6$ on these pairs.
* If also $t^2/n\ge C_D(|K|+\log(2n))$ for sufficiently large
  $C_D$, **every** pair with $E'(X,Y)\le-2$ has correct exterior
  predictions at both ends and a shared stationary rare inside
  error in the repaired palettes. In particular the pair has
  to change membership on $K$, and
  $$
           E'(X,Y)=|W'(X)\triangle W'(Y)|
                           -s|(X\triangle Y)\cap K|.           \tag{2}
  $$
  The same exterior conclusion holds at excess at least five
  by complementation.

The absolute probability convention is as in the restoration
theorem. In particular (2) includes pairs where neither end
was edited. The proof below only uses fixed-radius tests in
addition to those of the restoration, leaving the exception
arbitrarily small by choosing $D$.

## A supplementary name requires a clean vertex

Recall the [lower site](Restoring-Exterior-Stars.md#a-lower-site-that-loses-demand)
$S$ needing a supplement at $Z=S+q$. We have $q\notin K$.
For each exterior $k\notin Z$, the ordinary neighbor $X=S+k$
has a surplus on $q$. Write $W=W(X)$ and
$w=|W|-s|S\cap K|-1$, independent of $k$. Then $w=0$ or
$1$, and $Z$ lacks at least $w+1$ names of $W$. At $w=0$
the surplus vertex $X$ has a rare inside error.

We first show that $Z$ has **no exterior error**. If it had
one then the inside distance of $X,Z$ would be two, by
[the comparison of two ends with exterior errors](Exterior-Mark-Propagation.md#the-edge-rule).
Indeed they agree on $K$ and their inside words differ.
As the exterior error of $X$ moves, that of $Z$ must move
too and use a different name. Otherwise exterior cost is
nonnegative. Thus the new error at $Z$ is either an omission
on $q$ or a surplus on $k$. The second option can be excluded
by varying $k$. With an omission on $q$ we would have
$w(Z)\le0$ since $w+1$ or more names were lost among two
inside changes. Thus $z(Z)\le-1$.

Take an ordinary exchange $p\to j$ at both $Z$ and $X$,
with $p\in S$ and $j\notin Z+k$. By the exterior edge rule
both inside palettes stay fixed. The new vertex on the $Z$
side must have a surplus on $p$, since otherwise the loss
of all $s$ names there exceeds its starting capacity. This
surplus is stationary in the comparison across the two new
vertices. Consequently the exterior contribution is at least
zero, yet the inside distance is two, impossible on this edge.
This proves the claim.

The exterior contribution to $E(X,Z)$ is now minus one,
so the inside distance is at most two. In particular
$w=1$ would imply $W(Z)$ is obtained from $W$ by deleting
two names and $z(Z)=-1$. At $w=0$ either $z(Z)=-1$ and
$W(Z)$ lacks a single name, or $z(Z)=0$ and one name has
been traded.

### The case of offset minus one

If $z(Z)=-1$, apply again the common ordinary exchange
$p\to j$ above. The new vertex $Z-p+j$ must have a surplus
on $p$ by the loss capacity. The vertex $X-p+j$ has inside
palette $W$. If it is clean on the exterior, stationarity of
the surplus forces inside distance zero. Otherwise the inside
distance is even by the two-end comparison. Again this forces
inside distance zero, since the exterior contribution is
nonnegative. We have proved
$$
                  W(Z-p+j)=W,\quad z(Z-p+j)=w+1.              \tag{3}
$$
At $w=1$ take distinct exterior $p,r\in S$ and $j,l$ outside
$Z+k$. At $Z-p+j$ the surplus is on $p$ and the offset is
two. On the ordinary move $r\to l$, gain capacity $s-1$
requires an omission on $l$. But from $Z-p+l$ the same
final vertex must instead have an omission on $j$.
This is impossible. Thus only $w=0$ occurs.

### A single change

At a given $Z$ every supplement must be the **same name**.
If $z(Z)=-1$, apply (3) using $p,j$ avoiding the prescribed
points of any two such sites. This determines $W$ uniquely,
and each supplement is the unique member of $W-W(Z)$.
If $z(Z)=0$ choose a common exterior arrival $k\notin Z$.
Each step to $Z-q+k$ gains the $s$ names at $k$ and the
supplement. There is room for just one such additional
name in the gain list of capacity $s+1$. There cannot also
be a complementary removal at $Z$ since $z(Z^c)=1-z(Z)$
is positive in both cases.

Consequently an edited vertex either had just its single
exterior error cleared, or had just one inside change,
with all its exterior lists correct already. At a vertex
of the second kind choose an ordinary neighbor $X=S+k$ as
above, using the complementary rule for a removal. It has
one exterior error and a rare inside error. We have
$$
                   |W'(Z)\triangle W(X)|\le1,\qquad
                   Z\cap K=X\cap K.                            \tag{4}
$$
Indeed the addition supplies the one missing name of $W$,
possibly leaving the extra name from a trade. At a vertex
of the first kind take $X=Z$, with inside distance zero.
In either case the chosen representative originally has
one exterior error and a rare inside error.

## Paying for the change in the coupled comparison

For a pair $X,Y$ with at least one edited end, choose such
an original representative for each edited vertex, and the
vertex itself for an unedited one. Apply the
[two-role profile comparison](Deficit-Owners.md#several-roles-at-once)
to the two original representatives. Write its lists as
$K_0,Q_0$ and its counts as $u,v$ for each role. Inside and
exterior still refer to the global $K\supseteq K_0$.

For each edited role, $u=v=1$. Its two errors outside $Q_0$
are exactly the exterior one and the rare inside one.
Indeed the exterior owner lies outside $K_0$, so $v=1$
forces $u=1$, and rare names do not enter $Q_0$ by the
[frequency bound](Restoring-Exterior-Stars.md#a-lower-site-that-loses-demand).
The inside error must be on $K_0$ since the exterior error
already uses the other place. An unedited role with an
exterior error has **no** rare inside error, by the repair
rule.

Begin with $M$ from the profile comparison. On the global
inside lists use the original representatives, treating
shared rare inside errors as separate errors in the excess
formula. On the exterior use the final predictions at the
edited ends and the original readings at the unedited end,
if there is one. This produces the corrected excess in (1)
before any inside changes in (4), up to the following cost
from the unedited role.

Indeed on $K_0$ the fixed errors and the shortages enter
exactly as in $M$. Of the remaining errors on $K_0$, every
shared one is rare since an edited representative has only
one such error. Thus counting them separately is exactly
right. On $K-K_0$ and outside $K$, an unedited role has at
most its $v$ unrecorded errors, costing at most $v$ in either
direction in excess. There is no other contribution here,
since these owners have no shortages and the edited roles
have their predictions on them at this stage. All membership
bits on $K$ are preserved in the choice of representatives.
The exterior baseline itself cancels even if the exterior
points of a representative and of its final vertex differ.

For each edited role now change the at most one inside
reading of (4). This changes the corrected excess by at
most one, paid by $v=1$ at that role. For a rare name the
corrected contribution is its owner sign times the **sum**
of the two error indicators, hence still changes by at most
one. Thus (1) follows from
$$
                    -1+v_X+v_Y\le M\le4-v_X-v_Y.
$$
In the final palette an edited role has at most two rare
inside errors. To get the claimed bounds on $E'$ itself,
return instead to $M$ at the representatives and count
shared errors in the ordinary manner. This costs at most
two since the edited representative had just one unrecorded
inside error. The other costs are unchanged. Hence
$-3\le E'\le6$.

At a deficit of at least two, (1) requires a shared
stationary rare inside error, so both ends have correct
exterior predictions. For an entirely unedited pair use
[the exponential private test](Private-Errors.md#a-common-cutoff-for-any-bounded-number-of-vertices)
under the stronger hypothesis stated above. Its private
names have frequency at most $\delta$ and the new exception
can be made smaller than $n^{-D-10}$ by taking $C_D$ large.
A shared stationary private error must have an inside owner
by [the owner set for deficits](Deficit-Owners.md#the-owner-set-for-the-fifth-threshold).
Thus these unedited ends too have correct exterior predictions.
This gives (2).

All the additional requirements use tests on single vertices
within a fixed radius and comparisons between representatives
within one exchange of the original endpoints. For a uniform
ordered pair at any prescribed distance, the two representatives
can first be tested over **all** choices in these neighborhoods.
Uniformly sampled choices have uniform law conditional on their
distance by permutation symmetry. The union bounds cost at
most $O(n^4)$ for the representative comparisons. The other
local comparisons above are covered by the radius-four tests
in the restoration or by the same argument. The initial
exceptional exponents allow all these tests simultaneously.

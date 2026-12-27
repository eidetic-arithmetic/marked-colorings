# Restoring the exterior point stars in the presence of a rare inside error

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[Exterior propagation](Exterior-Mark-Propagation.md#statement) ·
[The two-role comparison](Deficit-Owners.md#several-roles-at-once) ·
[Private errors](Private-Errors.md#the-interval-for-all-good-pairs)

## The restoration theorem

Use the same sequence of equalized monotone complementary
extensions of marked savings on $KG(2n,n-1)$, with
$t/\sqrt{n\log(2n)}\to\infty$ for the first distance of
excess five. Fix $D\ge1$. Use the set $K$ of points from
[the owner theorem](Deficit-Owners.md#the-owner-set-for-the-fifth-threshold)
with exceptional exponent $D+100$. As there, exterior points
are those outside $K$ and exterior names are the names on
their retained lists, exactly $s$ per exterior point. Write
$W(X)$ for the remaining, inside palette on a middle set and
$$
                w(X)=|W(X)|-s|X\cap K|-1.
$$
A retained name of an inside point is rare here if its error
probability on the middle layer is at most
$$
               \delta=2^{-2|K|}n^{-D-200}.                     \tag{1}
$$
We say $X$ has a rare inside error when it errs on such a name.

There is a complementary system of middle palettes with the
following properties.

* At **every** vertex with a rare inside error all exterior
  readings have been restored to their point predictions.
  Other vertices keep their exterior readings.
* On all but a fraction $n^{-D}$ of the lower sites, the
  intersection of the new palettes on the middle extensions
  has size at least $s(n-1)+1$. The upper bound on the union
  below the complementary upper sites follows as well.
* Inside readings only change by the following rule and its
  complement. On a lower site missing its demand after the
  exterior restoration, at a single exceptional extension
  add an inside name present on **every other extension**
  of that site. Use this rule on the lower sites where the
  local tests below hold. Complementary removals do not delete
  an inside name previously common to all extensions of any
  lower site.

The conclusion is local to the three layers. It does not
assert that the new palettes have the same distance cutoffs.
In the range $t^2/n\gg |K|+\log n$ with sufficiently large
constant depending on $D$, the exponential version of the
[private error lemma](Private-Errors.md#a-common-cutoff-for-any-bounded-number-of-vertices)
ensures that every typical two-unit deficit has a shared
stationary error this rare. Its owner is inside by the owner
theorem. Thus in this range the operation restores the exterior
names at **both ends** of all such deficits. The size of $K$
is bounded by a fixed power of $\log(2n)$.

## Two rules for a surplus

Call an exchange ordinary when it moves only exterior points.
We use the edge rule of [exterior propagation](Exterior-Mark-Propagation.md#the-edge-rule).
All vertices and pairs used in a local calculation will be
regular for that rule and for the two-role comparison. Failure
probabilities are accounted for below.

Suppose $X$ has a surplus, a single exterior error $a$ with
owner $q\notin X$. Its actual offset is $z(X)=w(X)+1$.
On any ordinary step avoiding $q$ the inside palette stays
fixed. If an exterior error remains, either it is the same
surplus or its owner is on the new step. A step clearing the
error entirely requires $w(X)=0$.

In particular
$$
                        -1\le w(X)\le1 .                      \tag{2}
$$
Indeed on an ordinary step avoiding $q$ the loss is at least
$s$, since retaining a surplus at a newly departed point
would require losing $a$. The gain is at least $s-1$.
Use the [two capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
$s+z(X)$ and $s+1-z(X)$. At $w(X)=1$ the gain capacity forces
a new omission on the arriving point, at actual offset zero.

### Two forbidden configurations with a rare inside error

Except on mass at most $n^{-D-20}$ of middle vertices $X$,
neither of the following configurations occurs at $X$ with
both a surplus $a$ as above and a rare inside error.

1. $w(X)=-1$.
2. $w(X)=0$ and for some exterior $k\in X$ and inside
   $h\notin X$, the neighbor $T=X-k+h$ has the same surplus
   $a$ and lacks an inside name of $W(X)$.

For the first configuration move $X$ through any sequence
of disjoint ordinary exchanges avoiding $q$. Its inside
palette stays fixed. A surplus always remains, since it cannot
clear at $w=-1$ and an omission on an arrival would require
loss $s+1$ at capacity $s$. The surplus can move to the
last departure, which is never touched again.

For the second, make the same disjoint ordinary exchanges
at $X$ and $T$, avoiding also $k$. We claim that both
inside palettes stay fixed and the two current vertices
keep a common exterior surplus. Indeed suppose the rule
holds before a step. It fixes both inside palettes on the
step, and neither new exterior error can be on $k$. In the
comparison removing $k$ and inserting $h$, the first
new vertex loses all $s$ names of $k$ and at least one
inside name. Its loss capacity requires a surplus since
$w=0$. This surplus must remain present at the second new
vertex, or a further loss would exceed capacity. Its owner
is either the previous one or the last departure, absent
at both new vertices. This proves the claim by induction.

For the estimates take $X$ uniform and fix choices of $q,k,h$
in advance, omitting the last two if unnecessary. Draw $Z$
uniformly with the same membership as $X$ on $K$ and on the
one or two prescribed exterior points, independently given
these bits. Use a uniform shortest path from $X$ to $Z$.
Every vertex at each time (waiting at $Z$ if needed) is
uniform by permutation symmetry on the other points and
preservation of the prescribed bits. For the second rule
only use the prescribed memberships for which $X-k+h$ makes
sense. The parallel vertices then have failure probabilities
bounded by the unconditional ones, when counted together
with this membership event, since exchanging $k,h$ is a
permutation of the ground. A union bound over the path times,
all $O(n^3)$ prescriptions and all incident edges suffices
with the chosen exceptional exponent.

If a rare inside error was present initially, choose one
deterministically at $X$. It has to persist at $Z$ since its
owner did not move and the inside palette stayed fixed. The
probability of this event is at most $2^{|K|+2}\delta$ for
each prescription. Indeed in a class of prescribed bits of
measure $\alpha$, conditional on any starting vertex, the
specified rare name occurs at $Z$ with probability at most
$\delta/\alpha$. Sum over the bit classes. By (1) a union
bound proves both assertions.

## A lower site that loses demand

Restore all exterior names at the vertices with a rare inside
error, including at their complements. Consider a lower site
$S$ where the intersection would now be too small. Some
exterior name $a$ originally common to its extensions must
have disappeared. Its owner $q$ lies outside $S$, since only
a surplus can be deleted. Thus **every extension except
$S+q$ has the same surplus** $a$ and no other exterior
error. At least one of them has a rare inside error. In
particular there is at most one lost name, by choosing an
exterior extension distinct from either putative owner.

Take any exterior $k$ outside $S+q$ and put $X=S+k$. Every
such $X$ has the same inside word $W$ by (2) of the
[edge rule](Exterior-Mark-Propagation.md#statement) on the
exchange of the added points. Put $w=|W|-s|S\cap K|-1$.
For each inside $h\notin S$ write $T=S+h$.

If $X$ has no rare inside error but $T$ does, then
$X\to T$ is full. To see this, use the [local lists of the
two-role comparison](Deficit-Owners.md#several-roles-at-once).
Both have $v=u=1$ because both have an exterior error.
Their single unrecorded inside errors differ, since the
one at $T$ is rare and every recorded name in the extraction
has probability greater than (1). Indeed the
[construction](Deficit-Owners.md#building-the-classes) adds
only names of probability at least $\eta n^{-D-105}/2$
with the chosen exceptional exponent. The common
surplus is stationary. Hence the actual excess equals the
quantity $M_{XT}$ in (2) of the two-role comparison and is
at least one. This proves fullness.

If $w=-1$, $X$ cannot have a rare inside error by the first
forbidden configuration. A $T$ with one would require a
full step losing $s$ and gaining $s+1$. In particular the
inside lists of $X,T$ have difference only in the gain
direction. We will rule this out by propagation. Make the
same ordinary disjoint steps at $X,T$ avoiding $q,k$ as in
the second forbidden configuration. The first vertex keeps
a surplus by the first rule. Both inside words remain fixed
on the step. Their difference of $s+1$ together with the
$s$ names at $k$ already uses the entire edge bound. Thus
both new vertices must still have the same exterior surplus.
The rare inside error at $T$ would persist to the end. This
has the same probability estimate as above, with the final
vertex $Z-k+h$ in place of $Z$ and the selected name based
on $T$. In a prescribed bit class, the substitution $k\to h$
is a bijection onto a class of the same measure. Include this
third exclusion among the local tests. This eliminates
$w=-1$.

If $w=0$, a $T$ with a rare inside error when $X$ has none
would have to be reached by a full step. This forces
$z(T)=0$, hence $w(T)=-1$, already excluded. Thus $X$
has a rare inside error. By the second forbidden
configuration, every $T$ contains $W$.

If $w=1$, every $T$ also contains $W$. Indeed make one
ordinary exchange at $X,T$ avoiding $q,k$. Both inside
palettes are unchanged, and the new vertex on the first
side has actual offset zero by (2). In the comparison
removing $k$ it loses all $s$ names at $k$, leaving no
room to lose an inside name.

## The exceptional extension

We have $w=0$ or $1$, with $W$ common to all extensions
other than $Z=S+q$. The exterior lists of all exterior
points in $S$ occur throughout those same extensions.
Only $Z$ might lose a name of these lists. If so, its
exterior error is stationary in $X\to Z$ while that at
$X$ moves. The [two active ends calculation](Exterior-Mark-Propagation.md#the-edge-rule)
gives inside distance zero or two, since $X,Z$ agree on $K$.
The exterior contribution to the excess is zero, so the
inside words are equal by the edge bound. Thus at $w=1$
the loss of one exterior name is affordable. At $w=0$,
$Z$ has the same rare inside error as $X$ and the exterior
loss has been restored. Neither permits a deficient site.

Consequently all natural exterior lists of $S$ are
available. The failure means that $Z$ lacks at least $w+1$
names of $W$. Adding **one** missing name there suffices
because the deficit is at most one. Choose one for each
such site and make the complementary removals. Each added
name was present on every other extension of $S$, so the
corresponding removal at $Z^c$ cannot remove a name common
to all middle extensions of any lower site. Indeed every
immediate subset of $Z^c$ has an extension with $q$ in
place of its deleted point, missing the name originally.

### Simultaneous additions and removals

It remains to ensure the newly used common names survive
the removals. Suppose the chosen name $L$ at $Z=S+q$ were
removed elsewhere on $S$, say at $C=S+b$ with $b\ne q$.
The removal, coming from the complementary repair, requires
a column at $C$ on which every exchange loses $L$. By the
original presence of $L$ on all extensions of $S$ other
than $Z$, this column must add $q$. In the upper set
$C+q$, every middle subset other than $C$ must then have
an exterior omission on $q$, by duality with the common
surplus rule. This includes $Z$.

At $X=S+k$ for ordinary $k\ne q$ we have a surplus on $q$,
and $Z$ has an omission on $q$. The inside distance is zero
or two as before, so it is two since $Z$ lacks $L$. For
$w=0$ this gives $w(Z)\le0$ since at least one name was
lost. For $w=1$ at least two names were lost, again giving
$w(Z)\le0$. Thus $z(Z)\le-1$. Now move from $Z$ to
$(C+q)-p$ for any exterior $p\in S$. Both have an omission
on $q$ and no other exterior error. The loss of all $s$
names at $p$ exceeds the loss capacity, a contradiction.
This proves simultaneous feasibility.

All local requirements used at $S$ concern its extensions
and a bounded number of further exchanges. We may require
all tests above at every vertex within radius four of every
extension. For uniform $S$, each uniformly sampled extension
and each uniformly sampled vertex at a prescribed distance
from it are uniform. The extra union bound costs at most
$O(n^9)$, absorbed by the margins above. Make the inside
repairs only at the sites meeting the tests. This proves
the theorem.

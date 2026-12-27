# An exchange away from the exterior error fixes the entire inside palette

**Nick Etz and Jason Gray**

Mathematical investigation and drafting assisted by OpenAI models.

[The owner set](Deficit-Owners.md#the-owner-set-for-the-fifth-threshold) ·
[The two capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)

## Statement

In the setting of [the owner set for the fifth threshold](Deficit-Owners.md#the-owner-set-for-the-fifth-threshold)
suppose again $t/\sqrt{n\log(2n)}\to\infty$. Take $K$ as there,
with any sufficiently large fixed exceptional exponent. Call
the points outside $K$ exterior and an exchange of two exterior
points ordinary. At a middle set $X$ let $W(X)$ be the actual
palette **after deleting all retained names of exterior points**.
Define
$$
                   w(X)=|W(X)|-s|X\cap K|-1 .                 \tag{1}
$$
The actual offset $z(X)=|P(X)|-sn-1$ equals $w(X)$ when all
exterior names are correct, $w(X)-1$ at a single exterior
omission and $w(X)+1$ at a single exterior surplus.

For any fixed $D$ we can take the initial exceptional exponent
large enough that the following hold.

* Except on mass at most $n^{-D}$ of middle sets $X$, there
  is at most one exterior error and the following rule holds
  for **every** ordinary exchange $X\to Z$ avoiding the owner
  of such an error at $X$. In the presence of the error,
  $$
                             W(Z)=W(X).                        \tag{2}
  $$
  If an exterior error remains at $Z$, either it is unchanged
  or its owner is one of the points exchanged. Otherwise the
  step is full and $w(X)=1$ for an omission or $0$ for a
  surplus.
* At **each** distance outside a fraction $n^{-D}$ of ordered
  pairs, if $E(X,Y)\le-2$ and $X$ has an exterior error then
  $$
                            w(X)\in\{0,1\}.                    \tag{3}
  $$
  This holds independently of the distance or how the
  endpoints differ on $K$.

In particular when $X\cap K=Y\cap K$, a typical two-unit
loss requires both ends to have distinct exterior errors with
moving owners and **exactly the same** inside palette. That
palette has offset zero or one by (3). Indeed in this case
$E(X,Y)$ is inside distance plus the signed contributions
of the exterior errors, and there is at most one at either end.
Here and below typical refers to the absolute exceptional
probability among all pairs at the given distance.

## The edge rule

Use the two-role partition in [Deficit-Owners](Deficit-Owners.md#several-roles-at-once),
mixing over all distances. Work first with an ordinary edge
$X,Z$ satisfying the partition conclusions. Suppose $X$ has
one exterior error $a$ on a point not exchanged. Its owner
is outside even the local $K_0$, so the class bounds
$v_X\le u_X$, $u_X+v_X\le2$ give $v_X=u_X=1$. Thus apart
from $a$, exactly one unrecorded error at $X$ has owner in
$K_0$.

Suppose also $Z$ has an exterior error. Again $v_Z=u_Z=1$.
Since all points of $K_0$ are stationary, (2) of the
[profile comparison](Deficit-Owners.md#several-roles-at-once)
gives
$$
       2+d_H(H_X,H_Z)+|F_X\triangle F_Z|=M_{XZ}\le4-2 .
$$
Thus these two pairs of records agree. The two inside palettes
differ in zero or two places, according as the unrecorded
inside errors agree or differ. Indeed every error other than
the exterior error at each end is on a point of $K_0$.
The two exterior errors contribute at least zero to excess
because $a$ is stationary. The edge bound forces inside
distance zero, and if the second error differs from $a$ it
must be on a moving point.

If $Z$ has no exterior error, the single stationary error
already costs one unit. Again the inside distance is zero,
and the step is full. For an omission its gain is $s+1$ and
its loss $s$, so the capacities force $z(X)=0$ and $w(X)=1$.
For a surplus we get $z(X)=1$ and $w(X)=0$. This proves the
rule. The failure probability at a uniform middle vertex
costs at most a factor $n^2$ over the failure probability
of the profile comparison on a uniform edge, by a union bound.

## Extending through arbitrary distances

Take an ordered pair satisfying the first theorem of
[Deficit-Owners](Deficit-Owners.md#the-owner-set-for-the-fifth-threshold)
with $E(X,Y)\le-2$ and an exterior error at $X$. Thus the
excess is $-2$ and all exterior errors of the pair are on
moving owners and unshared. Suppose $w(X)\notin\{0,1\}$.
Use any ordinary exchange increasing distance from $Y$,
obtaining $Z$. By the edge rule at $X$ this fixes the inside
palette and leaves one exterior error. Its owner either
remains the same or moves on this step. Hence it is still
moving between $Z,Y$ and its name differs from any exterior
error at $Y$, whose owner was already moving. In particular
$$
                   E(Z,Y)=E(X,Y),\qquad w(Z)=w(X).
$$
Indeed the inside readings and moving points in $K$ have not
changed, and each exterior error still contributes minus one.
This can be repeated using only the edge rule at the new
starting vertex. No profile test on the new pair is needed.

To control the probability, start with a uniform pair at the
given distance and continue at $X$ on a random shortest path
to $Y^c$, deleting the exchanges that touch $K$. At most
$|K|$ exchanges are deleted, so the final distance from $Y$
is at least $n-|K|>n-t$. At this distance the excess has to
be at least $-1$ by complementation.

Every path vertex after deletion is still uniform on the
middle layer. More explicitly, at each original time, apply
just the undeleted exchanges up to that time. This preserves
$X\cap K$ exactly and the experiment is invariant under all
permutations of the exterior points. Hence conditional on
$X\cap K$, the vertex is uniform with the prescribed inside
part, and the prescribed part has the ordinary marginal law.
Use this unconditioned experiment before testing the initial
pair. A union bound over the $n+1$ possible times and both
orientations, with exponent increased for example by ten in
choosing the owner set, proves (3).

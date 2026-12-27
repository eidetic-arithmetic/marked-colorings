# Common exterior lists along adjacent ordinary matches

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Forced match](Adjacent-Three.md) ·
[Rigidity of three-unit intervals](Signed-Intervals.md#rigidity-on-all-proper-intermediates)

## A directed graph

In the [actual marked setting](Opposite-Slices.md#two-distances)
suppose $q+r=n+1$. Fix a shortest four-unit interval,
with both offsets one and with its natural lists and
four residual names $L,P,R,Q$ as in
[the endpoint calculation](Three-Residual-Colors.md#the-lists-and-four-remaining-names).
Here $P,Q$ abbreviate $P_0,Q_0$. Write $K,V$ for the
common and unused exterior sets, each of size $m=r-1$.
Write $-x$ for complementation on the internal $2q$
points alone. When the exterior is unspecified take $K$.

Use the band $\max(m,2)\le |x\cap J|\le q-\max(m,2)$.
An ordinary vertex is clean with a singleton or pair
reading $H$ on the four residual names. Put a directed
edge
$$
                     x\longrightarrow y
$$
when $x,y$ are neighboring internal choices and $x,-y$
are ordinary with the same reading. We have seen that
[edges necessarily occur](Adjacent-Three.md#result)
when $q\ge2r+1$. All results below are local and do not
need this lower bound on $q$.

**Each component, ignoring directions, has the same
exterior point lists on every edge. All directed walks
have length at most three.** At a vertex with both an
incoming and an outgoing edge, the exterior lists cover
all but three names outside the natural internal lists.
They are exact on the whole exterior slice at this
internal vertex. The description below includes the
three remaining names and the possible internal error.

## The exterior lists of one edge

Let $\Omega$ be the $2sm+3$ names outside the natural
internal lists. For $x\to y=x-i+j$, the palettes at
$xK,-yK$ have zero excess between them. Hence $xK,yV$
have excess three at distance $r$. All their
[common lists](Signed-Intervals.md#an-additive-array-of-exterior-distances)
are full since $n-r<q$. In particular the two arrays of
changes from $xK,-yK$, using departures in $K+i$ and
arrivals in $V+j$, have the form
$$
              C_a\sqcup D_b\sqcup\{\alpha\},\qquad
              C_a\sqcup D_b\sqcup\{\beta\}.
$$
All point lists are disjoint of size $s$, with $C$
losses, $D$ gains, and the distinct extras outside these
lists. The extras are gains at singleton reading,
losses at pair reading. The changes are confined to
$\Omega$ and the two natural lists of $i,j$, since
only those names distinguish $xK,yV$.

**The exterior lists**, those indexed by $K,V$, lie in
$\Omega$. Indeed, in the internal cell $i,j$ the
natural change set $N$ consists of the two lists of
these points. If some member of $N$ is in neither
change set of this cell, each target must use its
sole error on that same natural name. The other changes
are then natural or residual, and both targets have the
same offset. For a common list error this determines
the residual reading: size zero or two specifies a
center and size one or three specifies a leaf by the
[point orientation](Ten-Coordinates.md#which-errors-can-occur-at-a-leaf).
Here the error has the same orientation on both sides,
since $i,j$ have the same actual memberships in the
two starting choices. Thus the change sets would be
identical, impossible. So the internal cell and both
extras together cover $N$, proving the claim.

At either ordinary end $x,-y$ the exterior lists and
the extra for that end are determined by its own
exterior steps alone. The intersection over all
$a\in K,b\in V$ is the extra, since $m\ge2$. Intersect
then over a row or column and remove the extra.

## Two consecutive edges

Write $u\to x\to v$. The two ordinary readings at
$x,-x$ differ in one bit, since $u,x$ are neighboring
ordinary choices with $H(u)=H(-x)$, and exact antipodes
have positive excess. By reversing the walk and applying
the internal antipode if necessary write
$$
                  H(u)=H(-x)=A,\qquad
                  H(x)=H(-v)=A+\rho
$$
with $A$ a singleton. For the first edge denote the
extras at $u,-x$ by $\alpha,\beta$, and for the second
those at $x,-v$ by $\gamma,\delta$. For a fixed exterior
step $a\to b$ write $E_1,E_2$ for the two unions
$C_a\cup D_b$ of common lists.

On the internal steps $u\to x$ and $-v\to -x$ the
changes are
$$
                  N_1+\rho,\qquad N_2+\rho
$$
with the respective natural sets $N_i$. Thus
$\alpha\in N_1+\rho$ and $\delta\in N_2+\rho$.
Also $\beta,\gamma$ lie in $\Omega\setminus\{\rho\}$:
each is confined to its interval and excluded from
the displayed change set of that interval. They are
distinct, with $\beta$ absent and $\gamma$ present
at both ordinary readings on $\Omega$. Neither $E_i$
contains $\rho$.

Make the exterior step simultaneously at $u,x$.
The resulting adjacent vertices have change set
$$
       ((N_1+\rho)-\alpha)\ \triangle\
       \{\gamma\}\ \triangle\ E_1\ \triangle\ E_2.
$$
The first set already has size $2s$ and is disjoint
from all the others. Thus if $E_1\ne E_2$, their
symmetric difference has size two and includes
$\gamma$. Likewise using $-v,-x$ it includes $\beta$.
The only possible replacement is therefore
$$
                       E_2=E_1-\gamma+\beta .
$$
This is impossible: it replaces a loss by a gain
while each list union has $s$ of each. The two readings
agree on all the names concerned.

Thus $E_1=E_2$ for every exterior step, and intersecting
along rows and columns identifies all exterior lists.
Together with the single-end observation this proves
constancy on each component, including across two
incoming or two outgoing edges. At a meeting of two
consecutive edges the exterior lists exhaust exactly
$$
                    \Omega\setminus\{\rho,\beta,\gamma\}.
$$
In particular the three unused names are independent
of which consecutive edges of the component are used
to identify them.

## What the whole exterior slice reads

Retain the orientation just used. At the internal
choice $x$, for **every** exterior $m$-set
$T\subseteq K\cup V$ the common exterior lists read
their point memberships. On $\{\rho,\beta,\gamma\}$
the readings are
$$
\begin{array}{c|c}
 T & \text{present}\\\hline
 K & \rho,\gamma\\
 V & \rho,\beta\\
 \text{all other }T & \rho .
\end{array}
$$
On natural internal lists the readings at $xT$ are
exact, with at most one exception. If $u\to x$ removes
$i$ and $x\to v$ adds $j'$, the only possible error is
one surplus on their common point when $i=j'$.

Indeed the end statements follow from the two ordinary
readings and complementation. In the first three-unit
interval $uK,xV$, every $xT$ with $T\ne V$ is a proper
intermediate. By [full-list rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates)
it reads $\alpha$ present, $\beta$ absent and the
lists for $V$ exactly. Its common list for the internal
arrival on that edge is also exact. Together with
$\alpha$ and the unchanged names, this puts $\rho$
present and makes every internal list correct except
possibly at $i$. Indeed the internal cell with $\alpha$
is exactly $N_1+\rho$ and $\alpha$ is a gain.

Likewise on the second interval $xK,vV$, every $xT$
with $T\ne K$ reads $\delta$ present, $\gamma$ absent
and the lists for $K$ exactly. Its only possible internal
error is on the arrival $j'$ of that edge since
the internal cell with $\delta$ is $N_2+\rho$ and
$\delta$ is a loss. Intersecting the two conclusions
proves the formula.

If either $-u$ or $v$ is ordinary, even this possible
exception disappears. For example when $v$ is ordinary
its reading and that at $u$ are different singletons
since in the second internal cell the two change sets
are distinct. Thus $u,v$ cannot be adjacent or equal,
so the two steps use four distinct points. Use the
opposite walk when $-u$ is ordinary.

## Bounding the length

Let $x_0\to\cdots\to x_l$ be a walk with $l\ge2$.
Its $l$ edge readings $H(x_t)=H(-x_{t+1})$ form a
walk along the eight-cycle of singleton readings and
incident ordinary pairs. This walk cannot immediately
reverse, since each internal edge has distinct change
sets in the two arrays. All changes of readings belong
to the same three unused names by the two-edge result.

Suppose there are four edges and restrict attention
to these. Reversing the walk and applying the internal
antipode if necessary, their sequence of readings is
$$
                       a,\ ab,\ b,\ bc ,
$$
with $a,c$ opposite in the four-cycle of ordinary
pairs. The unused names are precisely $a,b,c$.
The fourth residual name is on a list for a point
of $V$, since it is absent at $-x_1$.

At $-x_1$ the gain extra on the first edge is $c$.
Indeed $\rho=b$, and the loss extra at $x_1$ is $a$
by the following ordinary step to $b$. This leaves
exactly $c$ for the gain extra at $-x_1$.

Make one exterior step there, avoiding the point
carrying the fourth residual name, possible since
$m\ge2$. The new vertex thus reads $ac$ on the
residual names and all internal lists are correct.
Exactly $2s$ other names change from their common
values at the original four-unit endpoints. But
$ac$ is one of the two endpoint readings. Relative
to the other endpoint we have excess four at a
distance strictly below $q$: the original internal
distance was at most $q-2$ and the exterior move
adds one. This contradiction proves $l\le3$.

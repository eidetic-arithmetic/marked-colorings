# Exact losses on a product by taking diagonals

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

A two-mark site carries both a marked pair and an ordinary triple.
Choosing one triple **as a function of the pair** can preserve every
disjointness constraint between pairs. Averaging such choices gives
sharp losses. Changing just one value at a time lets us identify whole
stars in the original palette, even when a different price optimizer
could have been used on each diagonal.

## A product identity

For a finite graph $G$, nonnegative integer demands $d_v$ and $b\ge0$
names, write $L(G,d,b)$ for the minimum of
$\sum_v(d_v-|C_v|)_+$ over palettes $C_v\subseteq[b]$ disjoint
across every edge. Empty and repeated color classes are allowed.
The categorical product $G\times H$ requires adjacency in both
coordinates.

**Theorem.** If $H$ is finite, nonempty and vertex-transitive and
there is a homomorphism $G\to H$, then
$$
 L(G\times H,d\circ\mathrm{pr}_1,b)=|V(H)|L(G,d,b).
$$
Equality for a given palette is equivalent to optimality on every
diagonal $(v,f(v))$ with $f:G\to H$ a homomorphism. For sufficiency
it is enough to take the orbit of any one such $f$ under
$\operatorname{Aut}(H)$.

Indeed, each diagonal costs at least $L(G,d,b)$. The expected cost
over a uniformly relabeled $f$ is the cost on the product divided by
$|V(H)|$. A minimizing palette pulled back by $\mathrm{pr}_1$
attains this bound. Since the averaging works separately for every
$f$, equality gives the stated conclusion. The proof works with an
arbitrary sum of local costs depending on $v$ and $C_v$, and one may
iterate it over several factors.

## All savings on pairs

On $G=KG(z,2)$ with $z\ge4$, put
$d_{ij}=1+e_i+e_j$ for nonnegative integer weights of sum $W$.
Write $b=z-2+W-h\ge0$ and $a=2+h$, where $h$ is a nonnegative
integer.

**Theorem.** The exact loss is
$$
 L(G,d,b)=
 \begin{cases}
 0 & h=0,\\
 \binom a2 & 3\le a\le z,\\
 \binom z2+(a-z)(z-1)& a>z .
 \end{cases}
$$

For $h=0$ take the weight stars and use $z-3$ further stars and
one triangle on the remaining three points. For $3\le a\le z$
take the weight stars and one further star at every point outside
a fixed $a$-set. For $a>z$ take just $b$ of the weight stars.
This last case is sharp since every class has size at most $z-1$.

Suppose $a\le z$. Enlarge each class to a star or a triangle,
possible since two incident edges determine their common center
unless the third edge closes a triangle. With $s_i$ stars at $i$
and $j$ triangles, set
$$
 w_i=1+e_i-s_i,\qquad \sum_i w_i=a+j .
$$
These are signed integers. Write $p$ for the number of strictly
positive $w_i$, $s_0=\max(4,a)$, $s=\max(s_0,p)$, and $Q$ for the
sum of the $s$ largest $w_i$. Retain just the pairs on these $s$
points. Ignoring clipping and charging each triangle three times
gives
$$
 L_{\rm actual}\ \ge\ (s-1)Q-\binom s2-3j.
$$
Here $Q\ge a+j$. For $p\le s_0$ this gives
$(s_0-1)a-\binom{s_0}2+(s_0-4)j$, as required. For $p>s_0$
use $Q\ge p$ as well to obtain
$$
 (p-4)Q-\binom p2+3a
 \ \ge\ \binom p2-3(p-a).
$$
The last expression is strictly increasing from $p=s_0$ onwards
and at $s_0$ equals the asserted minimum.

## Which pairs are forced

Suppose $z>\max(4,a)$ and equality holds. Then $p\le s_0$,
all entries outside the top $s_0$ are zero since $Q=a+j$,
and every triangle lies inside the top $s_0$. There is no
deficit outside their induced graph and no overpayment on its
pairs in the enlargement. Pairing each top point with one outside
shows $w_i\le1$. Sorting gives $w_i\ge0$ there too. Let $P$ be the
set where $w_i=1$. Thus $|P|=a+j$, and every triangle lies on $P$.
The possibilities are precisely the following.

| Saving | $P$ | Triangle names | Pairs with deficit one |
| --- | --- | --- | --- |
| $0$ | three points | one on $P$ | none |
| $1$ | three points | none | all three in $P$ |
| $1$ | four points | one on three of them | the three edges from the fourth to the triangle |
| $\ge2$ | $a$ points | none | all in $P$ |

Indeed for $a\ge4$ we have $p\le a$. For $a=2$ the two other
possibilities would require covering a pair with no triangle or
covering all six pairs on four points by two triangles.
Neither is possible.

At each $i\in P$ all $e_i$ stars are full. At $i\notin P$
the $1+e_i$ stars all contain the edges from $i$ to $P$. Every
triangle is full. To see this, the enlargement has no overpayment
at any pair meeting $P$, so equality forces all those incidences
to have been present already. The only freedom is to drop at most
one incidence per pair outside $P$. These conclusions refer to
the original named classes. Each star has at least three edges
at its center, so its type and center are determined, and a
triangle cannot be mistaken for a star.

**Changing a single pair.** Two optimal palettes agreeing off one
pair $e$ have the same deficit vector, since the total loss is
fixed. For $h>0$ this vector identifies $P$ and the triangle if
present. Each named star retains at least two common edges and
hence its center if it remains a star. If a triangle is present
and $e$ is outside it, that name still contains the triangle. If
$e$ is in it, no star can turn into a triangle, since an inner
star retains at least $z-2\ge3$ concurrent edges and an outer
one retains all its edges to $P$. The two edges left in the
triangle determine it. This argument also handles $h=0$ when
the deficit vector does not determine $P$. Thus the entire list
of types and centers is unchanged and **no pair meeting $P$ can
change its palette**.

## Carrying equality through the product

Take $z\ge5$, $t=2q-r>0$ with $r=0,1$, and
$H=KG(m,t)$ for $m\ge M=qz-2r$. There is a homomorphism
$G\to H$. Use $q-r$ disjoint copies of the two letters of the
pair, and if $r=1$ append one color from a disjoint alphabet
of size $z-2$ using $z-3$ stars and the triangle on the other
three points. Thus **all the losses above multiply by
$\binom mt$**.

**Rigidity.** Suppose $z>\max(4,a)$. If $m>M$, or if
$m=M$, $t$ is odd and $h>0$, every minimizing product palette
has one common list of types and centers as above. Every pair
meeting the same $P$ has its full prescribed palette over
**every** $t$-set. Outside $P$ the allowed one-incidence
omissions can depend on the $t$-set.

For $m>M$, take all injections of the $M$ letters of the
construction into the $m$ letters of $H$. They are connected by
changing one letter to an unused letter at a time. Indeed one can
reach any prescribed range and exchange two assigned letters using
a spare in three moves. During one move, change the values of the
map one pair at a time. The pairs using the old letter are an
intersecting family and the new letter was unused, so all the
intermediate maps are homomorphisms. Every diagonal is optimal.
The single-pair observation transports the list unchanged along
the entire path. Each pair takes every $t$-set somewhere on these
diagonals, proving the claim.

For $m=M$ and $t$ odd, fix a pair $e$ and two $t$-sets differing
by one letter. Choose both ends of $e$ among the $z-3$ star
centers in the last alphabet. At $e$ either endpoint is available
independently of all other choices. Relabel to obtain two maps
taking the prescribed values there and agreeing everywhere else.
The deficit at $e$ is therefore the same for both values. Single
exchanges connect all $t$-sets, so the deficit vector on the
marked pairs is independent of the diagonal. Now $h>0$ identifies
the common $P$. Applying the same exchanges at every pair meeting
$P$ proves constancy of the palettes there. These pairs determine
the entire list of types and centers. Every remaining site occurs
on a relabeled diagonal, proving the stated restriction there too.

The boundary matters. With six unit marks, $t=3$, $m=M=10$ and
$h=0$, use the three letters of the ordinary triple as its
palette. This uses ten names and has zero loss. It has no full
marked star. The conclusion at positive loss used information
which disappears when every deficit is zero.

## The pair layer of a five-set saving

Take $z\ge6$ positive marks of total weight $W$ and $m\ge2z-2$
ordinary points. Use a minimum-mass first failure at order
$n=m+z$ with $n-9+W$ maximal classes. Thus each class is
nonstar. Delete any $m-7+h$ names, leaving $z-2+W-h$.
Write $D_2$ for the total residual deficit on the sites with
exactly two marks. For $1\le h\le z-3$ we have
$$
 D_2\ \ge\ \binom{h+2}2\binom m3+1 .
$$
For $h=0$ and $m>2z-2$ we have $D_2\ge1$. Equivalently, in the
latter range at least $z-1+W$ names must occur on this layer in
every trimming.

In fact the non-strict bounds hold for arbitrary intersecting
classes by the product identity. In equality, for each of at
least three marks $i\in P$, all $e_i$ corresponding names
contain every site consisting of $i$, any other mark and any
ordinary triple. An original member missing $i$ must then contain
every other mark, since a triple can avoid its at most five
ordinary points. For $z>6$ this is impossible. For $z=6$ its
only possibility is the set of the other five marks, and by
maximality the class is Hilton–Milner at $i$ with that exception.
This pays the entire weight in Hilton–Milner classes at at least
three points, contradicting the [one-center theorem](paid-block.md#theorem).

For example, on six unit marks and ten ordinary points, nine
arbitrary classes lose exactly **360** at best on the two-mark
layer. This sharpens the [180 bound](../../../proof-discovery/Two-Mark-Loss.md#theorem)
without any other layers. Equality can be attained by taking one
star at each mark and a second at three of them. Any four names
deleted from the thirteen of a first failure leave at least
**361** losses on this layer alone. With eleven ordinary points
the analogous four deletions leave ten names and positive loss.
At larger orders the number of deletions for this argument
increases with $m$. [Restriction to smaller grounds](Lower-Six.md)
can use all three lower layers to keep the deletion count fixed.

## Small replay

Run `python3 -B diagonal_loss.py` to enumerate maximal palettes
after capacity cuts for 23 weight profiles at all savings (42,060
candidates), and to check 620 pairs of flexible maps for odd $t$
through seven. The proof above is independent of this replay.

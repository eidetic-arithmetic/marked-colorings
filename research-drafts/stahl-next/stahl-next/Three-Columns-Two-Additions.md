# Losing at most three names on two deletions

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Three arbitrary weights below the quadratic threshold

For $k\ge2500$ and
$$
                      n\ge \frac{24}{25}k^2+k
$$
the exact price on the $k$-sets of $1+e(S)$ with nonnegative
integer weights of arbitrary total $W$ supported on at most
three points is $n-2k+2+W$. This gives a constant-factor
improvement on the order bound from
[one addition](Sharp-Palette-Growth.md#three-arbitrary-weights).
The new ingredient is an incompatibility between two successive
steps, each gaining two names.

## A simultaneous deletion lemma

Let $k\ge2500$, $N\ge0.96k^2$. In a proper coloring of the
$k$-sets of an $N$-set let the number of names be
$r=N-2k+2+s$ with $0\le s\le1.088k$. If deleting any one point
loses at least two names, **some pair deletion loses at most
three names**.

For each name take its core, the intersection of its sites.
Call a pair extra for this name when it misses the core but
meets all the sites. The graph of extra pairs has maximum
degree at most $k$, because a site avoiding a point has to
contain all its neighbors. It has at most $(k-c)^2$ edges
for core size $c$. Indeed any one site minus its core covers
the edges, and the same neighbor bound uses only $k-c$ points.

Choose distinct names one after another and for each prescribe
a linear forest using at most six fresh points which makes
all its sites unstable on every cyclic order containing the
edges. Allow the following choices, always using only points
not yet taken.

* Two core points suffice by joining them.
* A core point and an extra pair suffice by putting the core
  point between the two others.
* Three disjoint extra pairs suffice. Put their endpoints
  along a six-point path so that the pairs occupy positions
  $(1,6),(2,4),(3,5)$. A stable set hitting all three would
  need an independent triple on this path. None of
  $135,136,146,246$ works.
* Two vertices $x,y$ of extra-pair degree at least five on the
  remaining points suffice. Join $x,y$ and join two neighbors
  of each, using four distinct neighbors different from $x,y$.
  A stable site must contain both $x$ and $y$, since missing
  either would force the two joined neighbors.

Stop when no choice is possible. There are at most $s$ chosen
names by Schrijver's theorem, since all prescribed paths can
be put on a common cycle. On the remaining $v\ge N-6s$ points,
an unchosen name has at most one core point. With one, it has
no remaining extra pairs. With none, its remaining extra pairs
number at most $k+16$. Indeed their graph has matching number
at most two. Remove the at most one vertex of degree above four,
at cost at most $k$ edges. The endpoints of a maximal matching
now cover the edges and number at most four.

Write
$$
                     L=ks+r-2v.
$$
Counting core incidences on these $v$ points, the excess above
degree two sums to at most $L$. Also, the sum over chosen
names of $k$ minus their remaining core size, **plus** the
number of unchosen names with no remaining core point, is at
most $L$. This follows by budgeting $k$ per chosen name and
one per unchosen name. In particular the total number of
extra pairs, counted with multiplicities on the remaining
points, is at most $(k+16)L$, by the preceding bounds.

At most $3L$ core incidences lie at points of degree higher
than two, since $i\le3(i-2)$ for $i\ge3$. The number $B$ of
incidences between chosen names and remaining points of degree
exactly two therefore satisfies
$$
              B\ge 2v-r-3L.
$$
Here $L\le(k+13)s-N-2k+2\le0.133k^2$, whence
$B\ge N-13s+2k-2-3L\ge0.556k^2$. In particular $s>0$.
The number of pairs of degree-two points together in chosen
cores, counted with multiplicity, is at least
$$
        \frac{B}{2}\left(\frac{B}{s}-1\right)
          > 0.141 k^3 > (k+16)L .
$$
Thus some pair lies in more chosen cores than the number
of names for which it is extra. The two core degrees sum to
four, so deleting this pair loses at most three names.

## Adding the points back

Suppose a saving exists on three marks. On the $m=n-3$
ordinary points choose one actual name at each ordinary
site. Write $N_t=n-k+t$ for $0\le t\le k-3$ and let
$N_t-2k+2+s_t$ be the largest number of names seen on
$N_t$ ordinary points. We have $s_0\le k-2$ since adjoining
the marks to the omitted $k-3$ points leaves only $n-2k$
names. Put $q=\lfloor0.088k\rfloor$. We claim
$$
          s_t\le k-2+t-\min(\lfloor t/2\rfloor,q).            \tag{1}
$$

First, whenever $s_{t-1}\le1.912k$ we have
$s_t\le s_{t-1}+1$. To see this take a maximizing ground
of size $N=N_t$, write $s=s_t$ and let $h$ be the minimum
loss on deleting one point. Then
$$
              s\le s_{t-1}+h-1,\qquad
              Nh\le k(N-2k+2+s).
$$
Hence $h(N-k)\le kN$ and $h\le k+2$, so $s\le2.914k$.
Greedily matching disjoint pairs in distinct cores leaves
at least $N-2s$ points on which each unchosen core has
at most one point, by the same stable-site count as above.
Thus
$$
               h(N-2s)\le ks+N-2k+2+s.
$$
This gives $h\le4$ using $s\le2.914k$ and $N\ge0.96k^2$.
Now $s\le1.912k+3$, so $h\ge3$ would require
$2N\le(k+7)s-2k+2<1.92k^2$. Thus $h\le2$ as asserted.

Prove (1) by induction, noting that its right side never
exceeds $1.912k$. Only even steps $2\le t\le2q$ need more
than the one-step bound. At such a step this bound already
gives $s_t\le k-2+t/2+1\le1.088k$. If $h\le1$ the claim
follows at once. Otherwise the simultaneous deletion lemma
gives $s_t\le s_{t-2}+1$, proving (1).

## The final signed chains

Write $p=m-2k+2$. On a deep face in the
[anchored criterion](Three-Columns-Anchors.md#a-criterion-with-varying-ranks)
suppose $a\ge b$. The ordinary sites off the second side lie
on $N_{b-2}$ points. Thus even before imposing the anchor
the first list has at most
$$
       N_{b-2}-2k+2+s_{b-2}
       \le p+b-k+1+k-2+(b-2)=p+2b-3
$$
names. This is less than $d=p+a+b$. Interchanging the sides
covers all deep faces. At $h=k-1$ the criterion now gives at
least $p+2k-1=m+1$ ordinary names on the whole ground, also
impossible by (1). The usual coloring and one star for each
weight unit give the matching upper bound.

# Light optimized projections below thirty-one marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In the [six-cube matching tests](Matching-Squares.md#an-exact-projection),
the optimized [price projections](Flag-Price.md#orienting-the-flags)
can be taken with **at most six flags in each projected direction**
whenever $m\le30$. The same holds for $m=31$ if at least three
marks occur in every original direction. This lets both price
inequalities be applied in every direction under those hypotheses.

Use the [four-flag cap](Local-Curl.md#result) for $m\le31$.
In particular each original flag set in the folded five-cube
has at most four vertices, so all its internal orientations can
be made consistent as in the price argument. Choose the root
orientations to minimize the eligible boundary charges in each
component. Write $s_i,t_i,u_i=s_i-2t_i$ for marks, flags, and
marks outside flags on axis $i$, and $T_{\rm out}=\sum_{j\ne i}t_j$
for a projection along $i$. The combined projected price is at most
$$
          m-s_i+\left\lfloor(m-s_i-2T_{\rm out})/2\right\rfloor.     \tag{1}
$$
The same choices attain the other bound $m-s_i+2t_i$.

## Counting the original marks of a heavy direction

Fix projecting axis $i$ and transverse axis $j$. Write $h=t_j$
and let $a$ be the number of internal pairs of its folded flag
set along $i$. The groups in the price projection contain $a$
doubled original flags and $h-2a$ single original flags. The latter
are the boundary groups of $R_j$ in direction $i$, each needing
an original $i$-mark.

Let $N$ be the number of groups with no original $j$-flag that
create projected $j$-flags. They are outside those boundary groups
and each needs two original $i$-marks. With the internal orientations
aligned, each also needs an original $j$-mark. A group with zero
horizontal marks cannot have both $A=B'=1$. A group internal to
the vertical flag set has zero vertical differences, and a group
on its boundary has just one nonzero vertical difference. Every
horizontal mark in these $N$ groups lies outside the original flags.
If one slab receives $k$ projected $j$-flags, then
$$
  N\ge k-h+a,\qquad
  s_i\ge h-2a+2N\ge2k-h,\qquad
  s_j\ge2h+N\ge k+h+a .
$$
Thus $s_i+s_j\ge3k+a$. Every other original axis has at least two
marks by the [singleton bound](Checkerboard-Slabs.md#the-bound).
It follows that no slab has eight flags in a direction if
$m\le31$, and a seven-flag direction requires $m\ge29$.
If the other four axes have at least three marks each, a
seven-flag direction requires $m\ge33$.

## Eliminating seven flags at thirty marks

Suppose a slab has seven projected $j$-flags, with $m\le30$.
Let $x$ of the $a$ doubled groups retain their flags and let
$d$ of the $h-2a$ single groups project their flag into the
other slab. The first slab has
$$
                     7=N+x+h-2a-d
$$
flags along $j$. The other has $q=N+x+d=7-h+2a+2d$.
In particular $q\ge3$.

Put $w=u_j-N$. Any newly flagged group with exactly one horizontal
mark must be on the boundary of the vertical flag set, since an
internal or exterior group with aligned $b$ would need two
nonzero square bits and hence two horizontal marks. There are
at most $t_i\le4$ such boundary groups in direction $j$. Thus
$w\ge\max(0,N-4)$. Using $s_i\ge14-h$ and the eight marks in
the other four axes gives
$$
  a+d+w\le (2a-x)+d+w
            =s_j-(7+h)
            \le m-29\le1 .
$$
This excludes $h\le1$, which would require $N\ge6$. If $h=2$
then $N\ge5+a+d$ gives $a=d=0$. If $h=3$ then
$N\ge4+a+d$ also gives $a=d=0$. If $h=4$ then $a+d\le1$.
In all cases $3\le q\le5$.

Each single original flag assigned to the first slab leaves an
unflagged original mark in the other slab. Each of the $a-x$
annihilated doubled groups leaves two unflagged original marks
in each slab. The other slab therefore pays at least
$$
          q+(h-2a-d)+2(a-x)=N+h-x\ge7
$$
units along $j$. Its flag set of size three, four or five in
the folded four-cube has boundary at least eight, since that
graph is $K_{4,4}$. The boundary groups require at least one
price unit each outside $j$. Thus the other slab pays at least
15, and the seven-flag slab pays at least $7+4=11$ by the same
boundary test. Their combined price is at least 26.

In (1), $s_i\ge14-h$ and $T_{\rm out}\ge h$. Reaching 26
requires $m=30$, $h=T_{\rm out}=4$ and $s_i=10$.
Both slab prices must be their lower bounds, 11 and 15.
The seven-flag slab has price one in each of its four other
directions. The other slab has $q=3$ or $5$, with boundary
exactly eight. In $K_{4,4}$ this means that the set or its
complement on three vertices is a two-edge path. Its directional
boundary counts are $1,1,3,3$.

Each of the two directions of boundary size three needs
at least three original marks. In these directions there is
no original flag since $T_{\rm out}=h$. If a new flag occurs
there it occurs in both slabs, and the price-one slab permits
at most one. It needs at least one original mark in its group.
The price-three direction of the other slab then needs at
least two more original marks outside flags. If there is no
new flag, the three units are all original marks. But the
four directions outside $i,j$ have only
$m-s_i-s_j\le30-10-11=9$ original marks and each has at least
two. This is the contradiction.

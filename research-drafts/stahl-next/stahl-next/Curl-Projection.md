# Projecting the curl and repairing just the opposite pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The unconditional graph bound

For the [matching cube tests](Matching-Squares.md#an-exact-projection)
one has **$b_6\ge23$**. Consequently an odd graph of disjoint
pairs of five-sets on twelve points with $PRP^{\mathsf T}=0$
over $\mathbb F_2$ **uses at least 95 distinct vertices**.
Here $P$ records four-face incidences. No condition on common
neighbors, simultaneous replacements, degrees or colors is
needed. Indeed the average retained count on a matching is
$8/33$ of the total, and $23\cdot33/8=94.875$.

[The signed sevenfold covering bound](Seven-Cover.md#the-result)
improves 95 to **98** using the same $b_6\ge23$.

The proof uses just the [verified dimension-five minimum of
16](Matching-Squares.md#sharp-through-dimension-five). It does
not need any six-dimensional computation. The argument works
with the [ordinary curl](Matching-Squares.md#curl-and-removing-a-flag)
and improves the [two-slab projection](Two-Slabs.md#removing-one-axis)
by charging only the opposite pairs newly required on projection.

## The repair table in every dimension

Use bits $g_i$ on the edges of $Q_n$ with $n\ge3$. Write
$B$ for antipodal reversal. The tests are

* $r_i=g_i+Bg_i+\delta_i$ requires both opposite $i$-edges
  marked wherever it is one, with $\sum_i\delta_i=1$ modulo two.
* $c_{ij}=D_jg_i+D_ig_j$ requires a mark in each direction
  of that same square wherever it is one.

Remove direction $v$. Index its marked edges by vertices $S$
of $Q_{n-1}$. Call the two slabs 0 and 1, and let $m_H$ count
the horizontal marks there, with both copies counted when
both are marked. Move $\delta_v$ to zero by the [gradient
change](Matching-Squares.md#proof). The vertical bits $b=g_v$
now satisfy $b+\bar b=r_v$, where the bar denotes opposition
in the reduced cube. We may take **any** $b$ satisfying this
identity. Indeed an invariant change of $b$ is $D_v p$ for an
antipodally invariant potential $p$, by taking its values on
the two slabs to be reversals of each other and prescribing
their sum. Adding the whole gradient preserves the tests.

Restrict the horizontal bits and marks to the two slabs,
giving two projected problems. Both inherit the odd sum of
constants and all square requirements. We add marks only to
satisfy the opposite-pair requirements. For a reduced edge
$e$ in direction $j$ write $e_0,e_1$ for the lifts, and let
$$
 A=g_j(e_0)+g_j(e_1)=c_{vj}(e)+D_j b(e),\qquad
 B'=g_j(\bar e_0)+g_j(\bar e_1)=c_{vj}(\bar e)+D_j b(\bar e).
$$
Here $\bar e_t$ denotes the lift in slab $t$ of the reduced
opposite edge. A nonzero $c_{vj}(e)$ requires $e$ to meet
$S$ and at least one of $e_0,e_1$ to be marked.

On each unordered pair $e,\bar e$ let
$x=r_j(e_0)$ and $y=r_j(e_1)$, so $x+y=A+B'$.
The two new pair bits are $x+B'=y+A$ and $y+B'=x+A$.
Write $w$ for the number of the four lifts originally marked.
We can repair the projections as follows.

| $A,B'$ | additional marks |
|---|---|
| $0,0$ | none |
| different | at most one, and $w\ge2$ |
| $1,1$ | at most $4-w$ |

In the first row $x=y$ and the necessary marks are all present.
In the second row $x\ne y$, so one original antipodal pair
was required, contributing one mark in each slab. Just one
projected pair is required. In the last row fill in the whole
group if necessary. Different groups partition the horizontal
edges. If the total additional charge is $L$, then
$$
                        2b_{n-1}\le m_H+L.                     \tag{1}
$$
Changing $b$ before projecting leaves all original $r$ and $c$
unchanged. We can choose the less expensive repair.

## One sparse direction suffices in dimension six

Suppose $m\le22$ marks suffice. Some direction $v$ has
$s=|S|\le3$ and $m_H=m-s$. We show $m_H+L<32$ in every
case, contrary to (1).

### No opposite vertices in the vertical list

Here $r_v=0$ and we can choose $b=0$. A group with
$A=B'=1$ requires $e,\bar e$ each to meet $S$. Since no
two members of $S$ are opposite, the two witnesses have
distance four in $Q_5$. They determine the group uniquely,
since one is adjacent to the opposite of the other. Three
vertices cannot be pairwise at distance four. Indeed from a
common base two distinct flips of four bits differ in only
two positions. Thus there are at most two such groups for
$s=3$, at most one for $s=2$ and none otherwise.

Each such group contains at least two original marks, one
on the lifts of $e$ and one on the lifts of $\bar e$.
It costs at most two, hence at most $w/2+1$. Other groups
cost at most $w/2$. For $s=3$ we get
$m_H+L\le 3\cdot19/2+2<32$, and for $s=2$ the bound is
$3\cdot20/2+1<32$. For $s\le1$ only the at most five
edges meeting $S$ can cause any charge, at most one each.

### An opposite pair in the vertical list

Let $p,\bar p$ be that pair and set $b$ to zero off the pair.
The five reduced edges from $p$, together with their opposites,
give five groups. Outside these groups the only possible
charges come from the one further member of $S$, if present.
These add at most $5(s-2)$ since only one of $e,\bar e$
can meet that vertex.

In the five groups there are two choices of $b$, interchanging
$A,B'$ with $1+A,1+B'$ simultaneously. In particular the
number $t$ of groups with $A=B'$ is fixed. The other $5-t$
groups cost at most one each.

* If $r_v(p)=1$, exactly one of $b(p),b(\bar p)$ is one.
  In an equal group the two square bits differ, so $w\ge1$.
  Choose the orientation making at most $\lfloor t/2\rfloor$
  groups have $A=B'=1$. The cost in all five groups is at most
  $5-t+3\lfloor t/2\rfloor\le7$.
* If $r_v(p)=0$, take first $b=0$. Suppose $q$ of the $t$
  equal groups have $A=B'=1$. Both square bits are one there,
  so $w\ge2$. Alternatively take $b(p)=b(\bar p)=1$, leaving
  only the other $t-q$ equal groups to repair, at cost at most
  four each. The cheaper choice costs at most
  $5-t+\min(2q,4(t-q))\le5+t/3\le7$ in all five groups.

Thus $m_H+L\le22-s+7+5(s-2)\le31$. This completes the proof.

## What the graph bound gives for partial colorings

In [the colored incidence test](Interlace-Switches.md#a-simultaneous-test-with-no-private-face-or-six-set-hypotheses)
**the first condition alone forces at least 95 misses**.
Indeed integrate those bits on the components at each miss.
The resulting odd graph is supported on the misses, and the
theorem applies directly. With the [sevenfold improvement](Seven-Cover.md#the-result)
the same test gives 98, and [one more cube mark](Curl-Tight.md#result) gives 100.
More generally if one can leave
incidences unsolved at a set of $t$ colored sites, treating
them as additional misses in this same test, then the original
number of misses is at least $118-t$ by [the price and parity argument](Curl-Pressure.md#result).
Thus it suffices to sacrifice at most 28 colored sites to prove the sharp 90 bound.
Whether that can always be done below 90 is open.

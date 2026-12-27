# An exact switching theorem for odd interlacing

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## All ranks and all allowed pairs

Fix $k\ge2$ and a ground $U$ of $2k+2$ points. All matrices and
chains in the proof are over $\mathbb F_2$. A graph $R$ of
disjoint pairs of $k$-sets is identified with its symmetric
adjacency matrix on all $k$-sets. Let $P$ be the incidence matrix
of $(k-1)$-faces versus $k$-sets.

At $C$ and $i\notin C$ a switch toggles all edges from $C$ whose
unused pair contains $i$. Its opposite endpoints form the boundary
of the simplex on $U\setminus(C+i)$. For a fixed pair $p,q$ let
$B^{pq}$ consist of every edge with unused pair $pq$.

**Among all graphs with $PRP^{\mathsf T}=0$, there are exactly
two classes under switches.** The even class is generated from
the empty graph. The odd class is generated from any $B^{pq}$.
Membership is determined by the parity of the number of
interlacing edges in any order. In particular the parity is
independent of order. The switches used to pass between graphs
may use any $k$-set, even if the initial and final graphs have
restricted support.

Here is the dual criterion for an arbitrary list $\mathcal A$
of allowed disjoint pairs. There exists an odd graph in the
matrix kernel supported on $\mathcal A$ **if and only if**
there is no graph $T$ on forbidden pairs satisfying both
conditions below.

1. At each $C$ the graph of unused pairs of its incident edges
   has all degrees even.
2. Every ground pair occurs as the unused pair of oddly many
   edges of $T$.

Indeed the first condition is exactly orthogonality to every
switch under the edge dot product. To cancel the restriction of
$B^{pq}$ to the forbidden pairs by switches, it is necessary
and sufficient that this restriction pair to zero with every
element annihilating the restricted switches. Extending the
annihilator by zero on allowed pairs gives precisely condition 1.
All $B^{pq}$ have the same pairing with such a graph by the
switching theorem. This proves the criterion, including that
in condition 2 testing any one pair suffices.

### A consequence on twelve points

Let $\mathcal F$ be any family of at most 90 five-sets, with
no coloring assumptions. Take as allowed pairs the disjoint
members $C,D$ of $\mathcal F$ such that with unused points
$i,j$ there exist $q\in C,p\in D$ for which
$$
        C-q+i,\ C-q+j,\ D-p+i,\ D-p+j\notin\mathcal F .
$$
Then **a graph $T$ satisfying 1 and 2 exists on the forbidden
pairs**. Otherwise the [graph theorem](Unrestricted-Rows.md#the-graph-theorem)
applied to the odd graph given by the criterion forces at
least 91 members. This gives an obstruction independent of
any chosen representatives, local charges or private faces.

## Proof of the switching theorem

A switch preserves the matrix identity since it adds
$e_C v^{\mathsf T}+v e_C^{\mathsf T}$ with $Pv=0$. The
[deletion identity](Symplectic-Interlacing.md#a-signed-cycle-with-odd-count)
shows the switch contributes even parity in every order.
Also $B^{pq}$ satisfies the matrix identity. At two disjoint
$(k-1)$-faces avoiding $p,q$ there are exactly two complementary
extensions with this unused pair. At other rows there are none.
On the $2k$ points off $p,q$ exactly one unordered partition
interlaces, so $B^{pq}$ contributes odd parity.

It remains to generate every even graph with the identity by
switches. We give the filling argument explicitly.

### Invariant fillings on signed faces

A signed face consists of disjoint positive and negative sides.
Its size is the sum of their sizes. Let $\partial$ delete a
point, summed over all choices, using the augmented boundary
at size one. Let $\tau$ swap sides, and let $u_j$ be the
indicator of alternating signs starting positive at size $j$
in a fixed order. We have
$$
                      \delta u_{j-1}=(1+\tau)u_j\qquad(j\ge2)
$$
by the [word identity](rainbow-pairs.md#signed-faces-and-alternating-words),
with $\delta$ dual to $\partial$.

For $1\le j<|U|$, an invariant cycle $Z$ of size $j$ with
$\langle u_j,Z\rangle=0$ has an invariant filling.
First recall that every ordinary cycle in this range bounds,
since the signed complex is the boundary of the cross-polytope.
For a direct proof, split off one ground point with its two
signs. The parts containing each sign, after removing that sign,
are cycles on the smaller ground. Fill them there by induction,
using that a size-zero chain bounds on a nonempty ground.
Coning these fillings to the corresponding signs and taking
boundaries eliminates both parts. The remaining cycle avoids
the point and can be coned to either sign.

For the invariant assertion at $j=1$, there are evenly many
opposite singleton pairs. Match the pairs two at a time and
use the positive edge and its reverse for each match. For
$j>1$ choose $X$ with $Z=(1+\tau)X$. Then $\partial X$ is
invariant and
$$
         \langle u_{j-1},\partial X\rangle
            =\langle u_j,Z\rangle=0.
$$
By induction $\partial X$ has an invariant filling $Y$.
The ordinary cycle $X+Y$ has a filling $H$. Now $(1+\tau)H$
is the required filling of $Z$.

### Balancing the two sides

Orient the even graph arbitrarily, with directed matrix $W$.
As a chain of bidegree $(k,k)$ this has $(1+\tau)W=R$.
Let $d_1,d_2$ delete one point on the first or second side,
respectively. The invariant chain
$$
                       Z=(1+\tau)d_2 W
$$
is a cycle. On bidegree $(k-1,k-1)$ its boundary is
$PRP^{\mathsf T}$, and elsewhere it vanishes by two deletions
on the same side. The sum of $u_{2k-1}$ on $Z$ is the
interlacing parity by the deletion identity. Therefore $Z$
has an invariant filling $H$ of size $2k$.

We can take $H$ supported entirely in bidegree $(k,k)$.
Indeed suppose its largest first side has size $a>k$, and
write $H_a$ for the part of that first size. We have
$d_2 H_a=0$ since there is no larger first side and $Z$ has
first size at most $k$. At each first side, fill this second
boundary cycle in the ordinary simplex on the remaining ground.
This gives $H_a=d_2 Q$ with first size $a$. It works also for
an empty second side by the augmented convention. Add
$(1+\tau)\partial Q$ to $H$. This removes $H_a$ and its reverse,
introducing only sizes $a-1$ and $2k-a+1$ on the first side.
Iteration proves the assertion.

Now $d_2 H=d_2 W$ by taking the part with first size $k$.
Filling once more in the ordinary simplices gives $W+H=d_2 J$
with $J$ of bidegree $(k,k+1)$. Hence
$$
                     R=(1+\tau)d_2 J.
$$
Every term on the right is precisely a switch at the first
side and the sole unused point. This proves the theorem.

## A formula in complementary middle layers

For each $(k+1)$-set $S$ choose a bit $w(S)$ satisfying
$w(U\setminus S)=1+w(S)$. Then **every** odd kernel graph,
and no other graph, is given on disjoint $C,D$ with unused
pair $ij$ by
$$
 R_{C,D}=w(C+i)+w(C+j)
       +x_{C,i}+x_{C,j}+x_{D,i}+x_{D,j}                       \tag{1}
$$
as the incidence bits $x_{C,i}$ vary freely.

Indeed the two $w$ terms give a symmetric graph because the
complements of $C+i,C+j$ are $D+j,D+i$. For
$w(S)=[p\in S]$ it is the sum of $B^{pq}$ over the odd
number $2k+1$ of choices of $q$. Changing both bits of a
complementary pair $S,U\setminus S$ toggles every edge between
the facets of $S$ and the facets of its complement. This is
a sum of switches, one for each facet $C$ of $S$ at its
missing point in $S$. The remaining terms of (1) carry out
the arbitrary individual switches.

## A simultaneous test with no private-face or six-set hypotheses

**Update.** The [curl projection](Curl-Projection.md#what-the-graph-bound-gives-for-partial-colorings)
together with the [flag price](Flag-Price.md#twenty-six-marks-on-the-six-cube)
gives 110 from the first condition below alone. The proof with
both tests remains an alternative using the path count.

Return to a partial proper three-coloring of five-sets on twelve
points. Fix $w$ as above. First choose bits $x_{D,i}$ at colored
sites, requiring (1) to vanish whenever both endpoints are
colored. There is always at least one choice. Fix any function
$J(a,b)$ on distinct colors with $J(a,b)+J(b,a)=1$. Independently
at each complementary pair $S,H$ of six-sets impose
$$
             x_{C,S\setminus C}+x_{D,H\setminus D}
                       =w(S)+J(c_C,c_D)                       \tag{2}
$$
for colored facets $C$ of $S$ and $D$ of $H$, indexing by the
sole points indicated. Reversing $S,H$ has no effect. If both
sides are nonempty at least one has only one color, since the
two palettes are disjoint. Hence the right side is constant in
one argument and these equations have a solution. If one side
is blank, there are no equations at that split. For disjoint
colored $C,D$ add (2) at $C+i$ and $C+j$ to see (1) vanish.

At a miss $C$ use the graph $H_C$ of exterior pairs $ij$ with
$D=U\setminus(C\cup\{i,j\})$ colored. Give each such edge
the bit
$$
                    w(C+i)+w(C+j)+x_{D,i}+x_{D,j}.             \tag{3}
$$
Suppose one can choose the colored-site bits with (1) zero on
colored pairs so that

* at each miss, the sum of (3) is zero on every closed walk of
  $H_C$, and
* for each disjoint pair of misses each endpoint sees the unused
  pair with a common neighbor in its respective $H_C$.

**Then there are at least 91 misses.** The first test supplies
bits $x_{C,i}$ at each missed site by integrating (3) on paths
from one root per component. Thus (1) is supported on pairs of
misses. The second test ensures the two simultaneous replacements
at each end, so the [graph theorem](Unrestricted-Rows.md#the-graph-theorem)
applies. It also suffices that the second test hold only on
edges surviving (1), for some choice of integration constants.

The freedom in the first test is global. Equations (2) are a
starting solution on the colored pairs. One may add **any**
solution of the homogeneous four-term equations on those pairs.
In particular, at a single colored $D$ one may independently
choose a constant on each component of its own $H_D$ and add
that constant to $x_{D,i}$ for all points $i$ of that component.
This changes (3) at a miss opposite $D$ exactly when the two
unused points receive different constants. Thus the obstruction
at one miss need not vanish before the joint choice at the
colored sites.

# Separating a single color locally

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Partially color the five-sets on twelve points with three
colors, using different colors on disjoint sites. Assume the
misses are pairwise intersecting and every six-set contains a
colored site. Use the [state moves](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps).
Choose a connected component admitting a closed walk with an
odd number of crossings, as guaranteed there.

At a state $(C,T)$, $C$ is a miss whose seven-point complement
has a rainbow triangle when each edge is colored by its
complementary five-set. On $C+t$ the colored sites then have a
unique color $c_C(t)$. The triple $T$ takes one representative
$t_i$ of each color outside $C$. Put $B=U\setminus(C\cup T)$,
where $U$ is the ground set. For $x\in C$, if $B+x$ is missed
we can cross to $(B+x,T)$. Otherwise the color $i$ of $B+x$
gives a swap of $x$ with $t_i$ between the two entries of
$(C,T)$. Changing a representative within its class is always
allowed.

**If some color never mixes with the others at a single
$C,x$, at least 90 sites are missed.** That is, for each fixed
$C,x$ in the component take the colors of the realized swaps
as $T$ varies, ignoring crossings. No such list may contain
both the specified color and another color. The two other
colors may occur together arbitrarily. There is no restriction
on the number of points used in common by different colors at
different members.

Thus beating 90 requires a connected graph on the three
colors, joining two colors which occur together on such a
list. This condition is required in **every** component with
an odd crossing walk. The bound is sharp by strict majorities
on blocks of sizes $5,3,3$.

## The two groups

Take the groups of colors to be $\{1\}$ and $\{2,3\}$, with
color 1 as in the hypothesis. We use the
[two factors](Separated-Support.md#the-two-factors) and
[change of group](Separated-Support.md#a-change-of-group-needs-three-shared-points)
from the support argument. We recall exactly what is needed.
The support bound in that argument gave the present hypothesis
at the start, and ruled out the transfers below at the end.
We allow those transfers.

* In a component under swaps alone, the ground is partitioned
  into a first block $S$ and a second block $W$. The first
  exterior part is $S\setminus C$. The family of members is
  a product $Q\times\mathcal H$ on $S,W$. Exterior labels in
  the second block depend only on the member of $\mathcal H$.
  The swaps in the two blocks commute, and their availability
  depends only on the member and representatives in their
  own block. All swaps below are realized swaps.
* One block is distinguished, all crossing points being there.
  An interior point in the other block always swaps. Call a
  swap component of type I or II according to whether the
  distinguished block is the first or second.
* At a crossing $C=A+x,D=B+x$, put
  $L=\{z\in C:B+z\text{ missed}\}$ and
  $M=\{w\in B:A+w\text{ missed}\}$. The blocks stay fixed
  unless the type changes. On a change from I to II exactly
  $V=L\cup M$ moves out of the first block into the second.
  We call any change of type a **transfer**. With the
  orientation I to II,
  $$
                       u=|L|\ge2,\qquad v=|M|\ge1.
  $$
  The proof excluding $M=\varnothing$ and $|L|=1$ in the
  linked argument uses only the assignments of distinguished
  blocks, so it applies here as well.

A **region** is a connected component after omitting transfers,
but keeping the other crossings, swaps and representative
changes. It has fixed blocks and type. If there are no transfers,
the [two fixed-block arguments](Separated-Support.md#crossings-in-the-second-block)
give 90. Henceforth assume that there is a transfer and that
fewer than 90 sites are missed.

## The two layers of a type I region

Fix a type I swap component, and write
$$
 b=|S\cap C|,\quad c=|S\setminus C|,\quad
 r=5-b,\quad d=5-c,\quad |W|=r+d+2.
$$
Here $1\le b,c\le5$ since a crossing from the swap component
needs a point of $S\cap C$ and there are two other
representatives. The family $\mathcal H$ consists of $r$-sets
$Y$ in $W$ with labels on $W\setminus Y$ from the second group.
Both labels occur. We need its opposite family $\mathcal H^*$
of $d$-sets in $W$, also with both labels.

Fix any crossing from the swap component, with $E=C\cap S$,
crossing point $x\in E$ and first representative $t$. This
same crossing is possible for all $Y\in\mathcal H$ and pairs
$a,b'$ representing the two labels there. It gives the
opposite member
$$
       F\cup Z,\qquad F=(S\setminus(E+t))+x,\qquad
       Z=W\setminus(Y\cup\{a,b'\}).
$$
Take these $Z$ with the opposite labels restricted to
$W\setminus Z$ as $\mathcal H^*$. The members $F\cup Z$
are in one swap component. Changing a representative at $Y$
gives a swap on the opposite side, and a swap at $Y$ can
be performed keeping the opposite member fixed, as in the
[fixed-block proof](Separated-Support.md#crossings-in-the-first-block).

The labels at $Z$ are determined by the labeled family
$\mathcal H$. They agree on $a,b'$, and for each $z\in Y$
the label at $Z$ is the color of the swap at $z$, since the
opposite member contains $B$. For example a swap to $a$ is
possible precisely when $Y-z+a$ is present with $z,b'$
representing the former colors of $a,b'$. This follows by
using the two representatives in reverse. This description
does not depend on which crossing was fixed.

Conversely, every choice of these two labels at $Z$ within
$W$ gives a crossing back at $x$ with the same $t$. Indeed
the small side of the original state is $B$ and its only
missed extensions are by $L\subseteq S$. Neither of the two
new representatives nor $t$ can be used to swap out $x$.
Changing the choices one at a time keeps the endpoint in
the original swap component. This proves reversibility
between $\mathcal H$ and $\mathcal H^*$ even at a transfer.
For a crossing without transfer the entire opposite factor
is $\mathcal H^*$ by reversing the construction.

There is a Boolean function $f$ on the $(r+1)$-sets in $W$
such that $\mathcal H$ consists exactly of the $r$-sets
having extensions of both values. Likewise $\mathcal H^*$
consists of the complements of $(r+2)$-sets containing both
values. To see this, use the
[Johnson integration](Exchange-Blocks.md#integrating-the-two-colors).
On the edge $Y+a,Y+b'$ put bit one if and only if
$Y\in\mathcal H$ and $a,b'$ have different labels there.
Reversibility maps these bits by complementation to those
defined from $\mathcal H^*$ on the $(d+1)$-sets. Triangles
with common intersection have even sum by the labels.
Triangles with common union do too by complementation.
Thus the bits are differences of $f$, as claimed. In particular
$f$ is nonconstant and
$$
                     |\mathcal H|\ge r+1,\qquad
                     |\mathcal H^*|\ge d+1.                    \tag{1}
$$
For instance take one $Y$ and its representatives. Each
$z\in Y$ swaps to one of them, giving $r$ further members.
For the reverse bound one may use the opposite labels at
$Z$. Each $z\in Z$ has a label at $Y$, so exchanging $z$
with the representative of that label gives another member
of $\mathcal H^*$.

## The effect of a transfer

At a transfer I to II keep the notation just used and write
$P=S\setminus V$ for the smaller first block. Put
$$
        p=b-u,\qquad q=c-v-1,\qquad |P|=p+q+1.
$$
The member on side I takes $p$ points of $P$, $u$ of $V$,
and $Y\in\mathcal H$ on $W$. Side II takes $q$ points of
$P$, $v+1$ of $V$, and $Z\in\mathcal H^*$ on $W$.

**Both entire products occur** in the respective swap
components. Within $V$ interchange the shared point with
any point exclusive to either side. This works by the
definition of $L,M$, since both small sides see all three
labels. Within $P$ interchange the representative $t$ with
any point on either exclusive side. These exchanges preserve
the crossing because the only possible swaps of $x$ at the
two ends are with points in $V$. For example replacing $t$
by $t'$ at $C$ cannot enable the swap $x\to t'$, as the
missed extensions of $A$ are precisely by $M+x$. In the
reverse direction $x$ lies in the second block and changing
the first representative does not affect it. Each change
keeps the two swap components fixed, so also keeps $V$
fixed. This permits every distribution within $V$ and $P$.
Varying the choices on $W$ as in the preceding section gives
the two entire products. In particular this counts at least
$$
  \binom{u+v}{u}\binom{p+q+1}p(6-b)
       +\binom{u+v}{v+1}\binom{p+q+1}q(6-c)                   \tag{2}
$$
misses. At the type II end we record its **shape**
$(q,p+1)$, the numbers inside and outside its member in
the first block.

## Two transfers in the same type I region

Follow any path inside this region between transfers. At the
start use counts $b,c$ and family $\mathcal H$. Record a member
on the $b$-layer of $S$ by its actual intersection $E$ with
$S$ after an even number of crossings, and by the complement
of that intersection after an odd number. Call these the
positive and negative orientations. The labeled factors are
$\mathcal H,\mathcal H^*$ respectively. We can reverse the
convention to take $b\le c$. This replaces $\mathcal H$ by
$\mathcal H^*$, which has the original family as its opposite
by reversibility. The recorded sets change by at most one
exchange at every step.

For a transfer in either orientation use its actual counts
in the formulas of the preceding section. On a recorded
$b$-set $E$ put
$$
   m(E)=|P\cap E|-p\quad\text{in the positive case},\qquad
   m(E)=|P\setminus E|-p\quad\text{in the negative case}.
$$
Call this choice of orientation, $P,p$ a cut. Write $L_0$
and $L_1$ for the levels $m=0,1$. By the two products,
$L_0$ occurs throughout its layer in the type I swap component,
with its specified orientation. The entire $L_1$ occurs in
the type II component in the **opposite** orientation, using
the same convention of recording intersections with the
old $S$. The latter follows by complementing, since
$|P|-q=p+1$.

No recorded set can occur in both orientations in this
description, even when considering several cuts along the
path. Each occurrence has its whole corresponding factor
on $W$, and one can take disjoint members of $\mathcal H$
and $\mathcal H^*$ by their defining relation. This would
give disjoint misses. Nor can a set on $L_1$ occur in the
same orientation inside the type I region, as the same actual
miss cannot have two types. Hence every path in the region
starting at the cut stays in $m\le0$.

Two distinct cuts at the ends of the path therefore satisfy
these tests.

* Each zero level lies inside the other's $m\le0$. Once an
  endpoint is reached one may traverse its whole zero level
  by swaps.
* The one levels are disjoint. Overlap in equal orientations
  would give the same actual type II member, hence the same
  smaller first block and shape, making the cuts equal.
  Opposite orientations are impossible as above.
* The zero levels can overlap only for equal orientations.
  Add (2) for the two cuts, subtracting the duplicated zero
  level count times $6-b$ for a positive overlap, or $6-c$
  for a negative overlap. This is still a lower bound, since
  it counts disjoint lists of first-block intersections with
  their respective minimum factor sizes.

The [finite check](transfer_cuts.py) gives the following
conclusion. Under 90, **two distinct cuts must have the same
orientation and both type II shapes must lie in**
$$
                         \{(0,3),(0,4),(1,3)\}.               \tag{3}
$$
Indeed the checker takes $1\le b\le c\le5$, both orientations,
and $2\le u\le b,\ 1\le v<c$ using the actual oriented counts.
For two smaller first blocks only their sizes and intersection
are needed. There are 11 ordered pairs passing all the
necessary tests.

Equal cuts also have equal orientations, and they lead to
the same type II swap component. In fact the entire second
product for that cut is determined, and each endpoint
contains it in its swap component.

## Locating an odd type II region

Every region has a transfer incident to it, by connectedness.
No odd crossing walk lies entirely in a type I region, since
one could start at an incident transfer and return there
with opposite orientation. In the odd walk through the whole
component, each excursion from type II through type I and
back to type II therefore uses an even number of crossings,
including the two transfers. It either returns to the same
type II swap component or has both endpoint shapes in (3).

Within type II a crossing without transfer changes the shape
$(a,b')$ to $(b'-1,a+1)$. This involution pairs the three
shapes in (3) with three distinct shapes outside that list.
Consequently an odd walk must visit a fixed shape $(p,p+1)$.
Indeed on all nonfixed shapes assign opposite bits to
involutive partners, assigning zero to all three in (3).
Every internal type II crossing changes the bit and every
excursion preserves it. Starting at a fixed shape, every
excursion returns to the same swap component and can be
replaced by swaps and changes of representatives. This gives
an odd walk within **one type II region** of fixed shape.

Keep this region, writing $P$ for its first block of size
$2p+1$, $N$ for the remaining $2s+1$ points with $s=5-p$.
All first-block exchanges are possible. Thus the region has
members
$$
                     \binom Pp\times\mathcal Y_0
$$
for some family of $s$-sets on $N$, with second-group labels
$c_Y$ independent of the first factor. Rename them as bits.
We will integrate the labels as in the
[fixed-block proof](Separated-Support.md#crossings-in-the-second-block),
accounting for all transfers out of this region.

## Contributions from its cuts

For each incident transfer we have the description above
with $q=p$ and $N=V\sqcup W$. For each incident type I region
use just one such cut. Indeed any further transfer from it
to the fixed shape must give the same cut, by (3). All the
choices in the two products were realized by the same two
swap components. Write $\mathcal Z$ for the type I product
projected away from $P$, namely
$$
                        \binom Vu\times\mathcal H.
$$
Each of these $s$-sets occurs with **every** $p$-subset of
$P$. These families for different incident regions and
$\mathcal Y_0$ are disjoint as lists. Their union
$\mathcal Y$ is pairwise intersecting since the misses are,
and disjoint first factors can be chosen. Hence the loss
is at least
$$
                           \binom{2p+1}p|\mathcal Y|.          \tag{4}
$$

For one cut, take the Boolean function $f$ on the $(r+1)$-sets
of $W$ found above. Complement its values if necessary so its
ones occupy at most half the layer. A **full** $r$-set has
all its extensions of value one. Put $e$ equal to their number.
We use this additional finite fact.

**If $e>0$, then $p=0$, $e=1$, $\binom{|V|}u=3$ and the
type I product has at least 45 members.** Indeed write
$l=|\mathcal H|$ and $m=|\mathcal H^*|$ for the numbers of
mixed lower and upper faces of $f$. Here mixed means that
both values occur on the incident sites. The actual bound
from the two products is
$$
        \binom{2p+1}p
           \left(\binom{u+v}u l+\binom{u+v}{v+1}m\right)<90.   \tag{5}
$$

For this check it suffices to use shifted families of ones.
An ordinary left shift of the ones right shifts the zeros.
For either family, in its respective direction, neither the
lower nor upper shadow increases. To verify this, pair the
faces interchanged by the transposition. For faces containing
both or neither of the two points, shadow membership after
shifting implies membership before. For a pair of faces, a
hit after the shift needs some hit before. If the less
favored face is hit afterwards, take a witness after
shifting. If it contains neither or both of the shifted
points, it already witnessed both faces before shifting.
Otherwise the witness survived on the less favored side,
so both paired witnesses were present before the shift. This proves both shadow assertions. Thus $l,m$,
each a sum of two shadow sizes minus a layer size, cannot
increase. The number $e$, counting lower faces outside the
shadow of the zeros, cannot decrease.

Repeat shifts to stability. The checker lists the resulting
families by increasing bit mask of a site. It allows inclusion
only after all earlier sites at one exchange have been
included. These are exactly the replacements moving one
point left. It counts both shadows of each value and tests
the displayed assertion whenever (5) holds with $e>0$.
There are 11 choices of balanced cut parameters remaining
under (2), and 5,303 shifted families counting repetitions
across those parameters. Run both finite checks with

~~~sh
leancap-run python3 -B transfer_cuts.py
~~~

The extra $s$-sets formed by taking $u$ points of $V$ with
a full $r$-set in $W$ therefore number at most three over
all cuts, and can occur only when $p=0$. Indeed two type I
products of size at least 45 would already suffice.

## Filling the missing terms

Define bits $g_Y(z)$ for all $s$-sets $Y$ of $N$ and
$z\in N\setminus Y$. Start with $c_Y(z)$ on $\mathcal Y_0$
and zero elsewhere. For each incident cut add the following
terms modulo two. At $Y=I\cup R$ with $I$ a $u$-set of
$V$ and $R$ an $r$-set of $W$, add
$$
                    [z\in W]\, f(R+z),                         \tag{6}
$$
interpreted as zero outside $W$. This is supported on
$\mathcal Z$ and the extra sets for the cut. Let
$\mathcal Y^+$ be the union of $\mathcal Y$ and all the
extra sets.

For disjoint $(s-1)$-sets $A,B$ of $N$ let $T'$ be the
remaining triple. We claim
$$
 \sum_{t\in T'}\left(
       g_{A+t}(a)+g_{A+t}(b')+
       g_{B+t}(a)+g_{B+t}(b')\right)=0,\qquad
                     \{a,b'\}=T'\setminus\{t\}.                \tag{7}
$$
Count the two sides separately even if $A=B$. To check the
original terms at $Y=A+t$ in $\mathcal Y_0$, a contribution
of one means that $a,b'$ represent the two colors there.
Move at $t$ using these two representatives. Lift the $A$
and $B$ sides by fixed disjoint $p$-sets of $P$, using the
remaining point of $P$ as first representative. A swap pairs
the term with another on its own side. A crossing within the
region pairs it with one on the other side. These pairings
are reversible.

A transfer instead pairs it with a term from (6) at $B+t$.
Here $t\in V$ is the shared point and $a,b'$ lie in $W$.
The two $f$ values differ, since $a,b'$ are representatives
at the type I endpoint. Conversely any term from (6) with
$t\in V$, $a,b'\in W$ and differing values comes from this
pairing. Indeed its $R$ lies in $\mathcal H$, and the whole
product construction realizes that crossing for any shared
point in the $u$-set of $V$, any first representative outside
the chosen first factor, and any such pair on $W$.

The remaining terms from each cut cancel on each side
separately. For the $A$ side with $|A\cap V|=u-1$, only
$t\in T'\cap V$ contributes. With one such point we already
paired the terms. With two, the remaining point gives two
copies of the same $f$ value. With three they are zero.
For $|A\cap V|=u$, only $t\in T'\cap W$ contributes and
each pair of points of $T'\cap W$ supplies its value twice.
All other sizes give zero. This proves (7).

## Integrating the bits

Between the $s$-sets and $(s+1)$-sets of $N$ use the incidence
edge bits
$$
               g_Y(z)+g_{N\setminus(Y+z)}(z).
$$
By (7) these integrate to a function $h$ on both layers.
Indeed the induced edge bits on the Johnson graph of $s$-sets
are sums via the union. Triangles with common union have
even sum automatically and (7) handles triangles with common
intersection. The [Johnson argument](Separated-Support.md#crossings-in-the-second-block)
therefore gives $h$ with
$h(X)+h(N\setminus X)=\alpha$ constant.

For $Y\in\mathcal Y_0$ we still have
$$
                          h(Y+z)=h(Y)+c_Y(z).                  \tag{8}
$$
The actual projected products in $\mathcal Y$ are pairwise
intersecting and disjoint as lists. Only an extra set needs
attention. If there is one, write it as $I\cup R$, where
$R$ is the unique full $r$-set of its cut. Here $p=0$ and
$\binom{u+v}u=3$ force $u=2,v=1$, $|W|=8$ and $r=d=3$.
Every exchange $R-a+w$ with $a\in R,w\in W\setminus R$
belongs to $\mathcal H$, since it has a one extension and
is not full.

First, $I\cup R$ cannot itself be $Y\in\mathcal Y_0$.
Suppose so. Write $z$ for the remaining point of $V$.
Choose $w\in W\setminus R$ with label different from that
of $z$ at $Y$, possible since both second-group labels
occur. Use $w,z$ with the unique point of $P$ as
representatives. The small side is $W\setminus(R+w)$.
For every $a\in R$, $Y-a+w$ is a type I miss by the preceding
exchange observation, so $a$ cannot cross, by disjointness.
It cannot swap to $w$ either, since a swap would stay in
type II. Thus $Y-a+z$ is missed.

For $x\in I$ crossing is also impossible. The small side
extended by $x$ is disjoint from the type I miss
$(V-x)\cup(R-a+w)$ for any $a\in R$. To rule out a swap
to $w$, take $Z\in\mathcal H^*$ disjoint from $R+w$.
Indeed $R-a+w$ is mixed, so there is some zero extension
of it, and adjoining that extension point to $R+w$ gives
a mixed five-set with complement $Z$. Now $Y-x+w$ is disjoint
from the type II product member $(V\setminus(I-x))\cup Z$,
so is colored. Hence $Y-x+z$ is missed too. Together these
give all six facets of $V\cup R$ missed, a contradiction.

Second, if the extra set $I\cup R$ is disjoint from
$Y\in\mathcal Y_0$, the latter must meet every
$I\cup(R-a+w)$ in $\mathcal Z$, so it contains every
$w\in W\setminus R$. The unused point of $N$ then lies in
$V$, where (6) contributes zero. This proves (8).

Along the odd walk in the type II region a swap preserves
$h(Y)$ by (8), whereas a crossing to $Y'$ gives
$h(Y)+h(Y')=\alpha+1$ by complementary extensions of different
labels. Thus $\alpha=1$. On the $s$-sets outside $\mathcal Y^+$
the function $h$ is therefore a proper two-coloring. Indeed
if $Y,Y'$ are disjoint there, the incidence edge from $Y$
to $N\setminus Y'$ has bit zero.

It follows that $|\mathcal Y^+|\ge D_2(5-p)$. For $p>0$
there are no extra sets, so (4) gives at least 90 by
the [rank-five table](Exchange-Blocks.md#the-sharp-value-in-rank-five).
For $p=0$, (4) gives at least $D_2(5)-3=97$. This contradicts
the assumed improvement in every case.

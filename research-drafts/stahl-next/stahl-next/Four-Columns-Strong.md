# Four arbitrary weights in every rank at quadratic order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge 5$ and $n\ge(k-1)^2$. Give four designated points
nonnegative integer weights of total $W$, with zero weights
elsewhere. On the $k$-sets require palettes of $1+e(S)$ names,
where $e(S)$ is the total weight in $S$. Disjoint sites must
have disjoint palettes. The minimum number of names equals
$$
                          n-2k+2+W.
$$

We give a local comparison that also works below this order.
Write $m=n-4$ and $p=m-2k+2$. In a saving to $p+3+W$ names,
with $m\ge 2k$, choose any one name on each ordinary site,
i.e. a site avoiding all four marks. Let $P(A)$ consist of
these choices on sites avoiding a set $A$ of ordinary points.
The proof shows that for some $A$ with $|A|\le k-5$,
$$
                        |P(A)|\ge m-2|A|-3 .                 \tag{1}
$$
All local comparisons at larger side sizes are independent of
$k$ and of the total number of ordinary names.

Here is the application. The site made from all four marks and
any $k-4$ ordinary points gives $|P(A)|\le p+2$ at $|A|=k-4$.
Thus any $n-k$ ordinary points see at most $n-2k$ names.
Add ordinary points one by one and use [the one-name growth theorem](Sharp-Palette-Growth.md#theorem).
The first new order $n-k+1$ is at least $(k-1)(k-2)$, so every
$v\ge n-k$ ordinary points see at most $v-k$ names. This
contradicts (1) since $|A|<k-4$. Ordinary Kneser coloring and
one star for each weight unit give the matching upper bound.

## The four columns

We use [the four-sign method](four-signs.md#palettes), with
a different second comparison. Trim all palettes to demand,
using the chosen ordinary names. For an ordinary side of
size $k-1-a$ call $a$ its deficit. Use the following notation.

* At deficit zero, $V_i(X)$ is the palette on $X$ with mark $i$.
* At deficit one, $M_{ij}(A)$ is the palette on $A$ with marks
  $i,j$. Write $H(A)=\bigcap_{j\ne1} M_{1j}(A)$.
* At deficit two, $K_i(E)$ is the complement of the palette on
  $E$ with the three marks other than $i$.

Put $s_i=1+w_i$. The three sizes are $s_i$, $s_i+s_j-1$ and
$p+1+s_i$. The first two kinds of palettes avoid $P$ of their
own sides, whereas $K_i(E)$ contains $P(E)$ and all $V_i(X)$
for $X$ disjoint from $E$.

We record two further facts. For any deficit-one side $A$,
the union of the columns $V_i(X),V_j(X)$ over all $X$ disjoint
from $A$, outside a $p$-set $C\subseteq P(A)$, has size at
most $s_i+s_j$. Indeed these names avoid the palette on $A$
with the other two marks, itself disjoint from $C$.

At disjoint deficit-one sides $A,B$ with $P(A)=P(B)=D'$ of
size $p+1$, complementary entries of $M(A)$ and $M(B)$
partition the names outside $D'$. In particular either tuple
determines the other and
$$
             V_i(X)\setminus D'\subseteq M_{ij}(A)
                 \qquad(X\text{ disjoint from }B).            \tag{2}
$$
Hence $V_1(X)\setminus D'\subseteq H(A)$ for such $X$.

## Signs and the first comparison

At each pair of disjoint sides of nonnegative deficits we
allow signs of three additional symbols $\alpha,\beta,\gamma$.
An introduced sign is available also at every subpair. It points
positive toward the first side and negative toward the second.
We describe the introductions in order. They all require
$P$ equal on the two sides, and $q$ denotes its common size.
All orders used are fixed once, including a total order of the
$K_1$ lists.

1. At $(0,0)$ with $q=p$ point $\alpha$ toward the greater of
   the vectors $V$ in lexicographic order, comparing columns
   from the first and using characteristic vectors of the
   sets of names. The vectors differ because equality forces
   the four entries to be pairwise disjoint, needing $W+4$
   names outside the $p$ where only $W+3$ exist.
2. At $(0,1)$ with $q=p+1$ point $\alpha$ toward the full
   (deficit-zero) side. At $(0,1)$ with $q=p$ and both signs
   of $\alpha$, point $\beta$ toward the full side.

The [variation identities](four-signs.md#detecting-a-change)
hold unchanged. At this last introduction fix the full side
$X$ and let $Y,Y'$ be opposite full extensions yielding
opposite signs with $X$. Their first columns differ. Otherwise
they must both equal $V_1(X)$, and all their other columns
avoid that common first column. The two-column union bound
at any deficit-one subset of $X$ makes each of these other
columns constant too. Hence for **every** deficit-two subset
$E$ of $X$, with $C$ the common list of size $p$,
$$
       K_1(E)=C\cup V_1(Y)\cup V_1(Y'),\qquad
       V_j(X)\cap K_1(E)=\varnothing\quad(j\ne 1).           \tag{3}
$$
Indeed the sizes force equality in the inclusion, and the
avoidance uses the two disjointness comparisons and $P(X)=C$.

## A stronger second comparison

At $(1,1)$ with $q=p+1$ and both signs of $\alpha$, introduce
$\beta$ as follows. Write the sides as $A,B$ and the common
list as $D'$. Call $A$ **strong** when

* all $K_1(E)$ on its deficit-two subsets agree in one list $K(A)$,
* $K(A)\setminus D'\subseteq H(B)$.

This depends only on $A$ and its palettes, because $M(A)$
determines $M(B)$. Otherwise call $A$ weak. Compare the two
sides in the following order.

* Prefer a strong side to a weak one.
* For two strong sides prefer the **smaller** list $K$.
* In a tie compare the tuples $M$ by any total order.

Here are the checks for this comparison. When $A$ is weak,
$$
          H(B)\cap \bigcap_{E\subset A}(K_1(E)\setminus D')
$$
has size at most $s_1-1$, taking only deficit-two subsets.
This set contains $V_1(Y)\setminus D'$ for every full extension
of $B$ avoiding $A$, by (2). For an $\alpha$ from that extension
with $P(Y)=D'$ this is impossible. In a full-full comparison
with common list $D'-\{d\}$, the first column on $Y$ must
therefore consist of the whole intersection and $d$.

If both sides are weak, all sources of $\alpha$ are full-full
with $d$ in both first columns. All other columns avoid $d$,
so are fixed by their containment in $K_j$ on the opposite
side minus $D'-\{d\}$. Comparing the first columns is also
independent of $d$, by cancellation of their common entry.
Thus both signs cannot occur.

The tuples $M$ cannot tie. If equal, the intersections of the
three entries containing $i$, for $1\le i\le4$, are pairwise
disjoint by complementary entries. At most one of them has size
at least $s_i$, since two have union inside an entry of size
$s_i+s_j-1$. By (2), a full extension with list $D'$ is
impossible. In a full-full comparison at least three columns
on both sides would need $d$, violating disjointness.

## The third comparison always points to the longer side at (1,2)

At $(1,1)$ with $q=p$ and both signs of $\beta$, introduce
$\gamma$ toward the larger of the two constant lists $K$.
Indeed both signs come from $(0,1)$, so (3) gives constancy
on each side. The constants differ. For if equal, take $X$
fixed on one side as in (3). Its column $j\ne1$ avoids the
common $K$. The other variation gives two first columns on
the same side as $X$, with union $K\setminus C$. This union
of size $s_1+1$ and $V_j(X)$ violate the two-column bound
at the opposite deficit-one side.

At $(1,2)$ with $q=p+1$ and both signs of $\beta$, introduce
$\gamma$ **toward the deficit-one side**. We prove that at
$(2,2)$ with $q=p+1$ at most one sign of $\gamma$ can occur.

Consider such a $(1,2)$ introduction at $A,F$ with common
list $D'$. Its sign of $\beta$ pointing away from $A$ must
come from $A,B$ with $B\supset F$ and common list $D'$.
Indeed any $(0,1)$ introduction fixes the deficit-one side
on the side of $F$, since $P(A)$ is too large. The comparison
at $A,B$ implies $B$ strong, since two weak sides are impossible.
Also $A$ is strong. Otherwise every comparison with $A$ would
favor the other side, so the other sign would have to come
from a fixed full $X\supset A$ with opposite variation $Y,Y'$.
But (3) gives constancy of $K_1$ on $A$, and every name of
$K(A)\setminus D'$ lies in $H(B)$ by (2) applied to $Y,Y'$
which avoid $A$. This proves strength. Consequently
$$
                        K(A)\ge K_1(F).                        \tag{4}
$$

In case of equality put $S=K(A)\setminus D'=K_1(F)\setminus D'$.
**Every** other $(1,1)$ comparison $A,B'$ with $B'\supset F$
also has a strong opposite side. Indeed $S\subseteq H(A)$
by strength of $B$, and $S\subseteq H(B')$ by strength of $A$.
If $B'$ were weak, take an $\alpha$ pointing toward $A$ there.
It must be from a full-full comparison $X_0,Y_0$ with common
list $D'-\{d\}$, by weakness of $B'$. Then
$$
             V_1(X_0)=(S-\{u\})\cup\{d\}
$$
for some $u\in S$. For any $j\ne1$, $V_j(Y_0)$ avoids $d$,
so by sizes equals $K_j(E)\setminus D'$ for any deficit-two
$E\subset A$. It is contained in $M_{1j}(B')$ by (2). This
entry also contains $S$ and is one name too small for the two
sets to be disjoint. Thus $u\in V_j(Y_0)$. This contradicts
$u\in H(A)$ by using the palette $M_{1l}(A)$ with $l\ne1,j$.

Hence all the $(1,1)$ comparisons here compare tied constants
and the same two tuples. They have the same sign. The other
sign must come from a fixed full $X\supset A$ with opposite
variation. By (3), $V_j(X)$ for $j\ne1$ avoids $S$ and $D'$
(the latter lies in $K(A)$), and so
$$
                (K_j(F)\setminus D')\cap S=\varnothing
                               \qquad(j\ne1).                  \tag{5}
$$

Now let $E,F$ be the two deficit-two sides with common list
$D'$ of size $p+1$. If $K_1(E)\ne K_1(F)$, the first rule
for $\gamma$ and (4) always point toward the larger one.
If equal, the first rule does not occur. Opposite signs from
the second rule would give (5) for both sides. Yet the required
comparison $A,B$ from the introduction $A,F$ has both sides
strong, so $S\subseteq H(A)\cap H(B)$. An $\alpha$ from a
full side $X_0$ extending $A$ with list $D'$ is impossible:
$K_j(F)\setminus D'=V_j(X_0)$ and $S$ would have to fit
disjointly in $M_{1j}(A)$ by (2). Likewise on the other side.
In a full-full comparison with common list $D'-\{d\}$,
each column $j\ne1$ on $X_0$ must contain $d$ by the same
argument, and likewise on the other side, impossible.
This proves the asserted consistency.

There is no need for the fourth symbol of the original rules.
At $(1,3)$ with $q=p+1$ any $\gamma$ comes from $(1,2)$
and points toward the fixed deficit-one side.

## Filling the cells

Use the [signed dual cells](rainbow-pairs.md#images-of-the-dual-cells)
on the ordinary points over $\mathbb F_2$. For each nonempty
face $(A,B)$ use the complex allowing positive ordinary names
from $P(B)$, negative ones from $P(A)$ and the available
auxiliary signs, forbidding opposite signs of a symbol in a
simplex. We seek equivariant chains of dual dimension
$d=m-|A|-|B|$ whose boundary is the sum at immediate enlargements.
When either side contains a site, use the ordinary simplicial
image of the subdivided cell as usual. Otherwise the two
deficits $a,b$ are nonnegative and $d=p+a+b$. Work in increasing
dual dimension. Each prescribed boundary is a cycle by two-step
cancellation. Unequal lists give a cone, and equal lists of
size different from $d$ allow a filling by the reduced homology
of a sphere. These checks use both the ordinary names and
the auxiliary symbols. The restrictions shrink under enlargement.

Assume (1) fails. We give the full check when the ordinary
lists agree in $q$ names, taking $a\le b$. Any symbol in just
one sign suffices for a cone. The bound from all four marks
gives $q\le p+2$ if $a\le3$.

* For $q<p$ no symbol can occur and the dimension suffices.
  For $q=p$ the only introductions are $\alpha$ at $(0,0)$,
  $\beta$ at $(0,1)$ and $\gamma$ at $(1,1)$. These handle
  those three cases by a cone or dimension. At $(0,b)$
  with $b\ge2$ any $\beta$ points toward the fixed full side,
  and $\gamma$ is absent. At $(1,2)$ all $\gamma$ signs agree
  by comparison on fixed deficit-two subsets. For $a+b\ge4$
  the dimension suffices.
* For $q=p+1$ at $(0,0)$ there is no sign and the sphere
  dimension exceeds the boundary dimension. At $(0,b)$ with
  $b\ge1$, any $\alpha$ points toward the full side, and no
  other symbol can occur. At $(1,1)$ no inherited $\beta$
  is possible and its own rule suffices. At $(1,2)$ no
  $\gamma$ from $(1,1)$ can occur with the deficit-one side
  fixed. Its own rule suffices. At $(2,2)$ and $(1,3)$ use
  consistency for $\gamma$. At $a+b\ge5$ the dimension suffices.
* For $q=p+2$, $(0,2)$ and $(1,1)$ are impossible by splitting
  marks one and three or two and two on the disjoint traces.
  This excludes their supersets as well. With a full side
  fixed no symbols occur. With a deficit-one side fixed,
  $\beta$ can come only from a full extension of that side
  and hence has just one direction. No $\gamma$ can occur
  there. We check $(1,2)$, $(2,2)$ and $(2,3)$ below. At
  $a+b\ge6$ the dimension suffices.
* For $a,b\ge4$ the failure of (1) gives
  $q+3<m-2|A|\le d$.

## Replacing the first symbol on two levels

At $(1,2)$ or $(2,2)$ with $q=p+2$, put $D$ equal to the
common list. Fix deficit-two subsets $E,F$ of the two sides.
Then $P(E)=P(F)=D$ by the local bound. Work only on extensions
of this fixed pair. Every column on a full side there meets
$D$, by the opposite $K_i$ bound. At an introduction of
$\alpha$ on two full sides $X,Y$ with common list $C$,
the two names of $D\setminus C$ must therefore be used, one
in all columns on each side. Indeed one name repeats on
the first side, so is forbidden on the second, where the
other must then repeat. In particular the two vectors are
$$
        V_i(X)=(K_i(F)\setminus D)\cup\{a\},\quad
        V_i(Y)=(K_i(E)\setminus D)\cup\{b\}
$$
for $\{a,b\}=D\setminus C$. Fixing either full side fixes
both vectors, since that side fixes $C$. Thus no $\beta$
arises at $(0,1)$. At an $\alpha$ introduction on $(0,1)$
the unique name of $D$ outside the common list occurs in
all columns of the full side.

At any $\beta$ introduction on two deficit-one sides $A,B$,
write $D'=D-\{a\}$ for their common list. Some $\alpha$
occurs. It forces $a$ in all columns on one full side, by
the preceding paragraph. By (2) this puts $a$ in **all six**
entries of one tuple, hence in none of the other tuple.
The side with $a$ in all entries cannot be strong, since
its constant would have to contain $a$ by $E$ or $F$.
Thus the other side is strong and preferred. Fixing one
of the deficit-one sides fixes both tuples and the sign.
Consequently at every proper extension of $(E,F)$ at most
one sign of $\beta$ occurs. No $\gamma$ occurs anywhere in
this region, since the $(1,2)$ introduction would require
a fixed deficit-two side with a smaller list, and the $(1,1)$
introduction requires $\beta$ from $(0,1)$.

We spell out the [local replacement](four-palettes.md#local-replacement-at-two-pairs)
for **each** of the original cells being checked, including
$(1,2)$ where $q=p+2$ and two signs of $\alpha$ alone could
reach the critical dimension. Temporarily replace each
$\alpha$ introduction on its proper extensions by the signed
ordinary names just found, toward the sides using them in
all columns. Pass these down as usual, and use no auxiliary
symbols in the alternative system. An enlarged ordinary list
continues to avoid every actual marked palette on the opposite
trace. One can choose a column outside the at most three marks
there. Thus at $(0,0)$ or $(0,1)$ any addition makes the lists
unequal, since an addition on the full side is in its columns.
At $a+b=2$ equal enlarged lists have size at most $p+1$ by
splitting the four marks. At $a+b=3$ they have size at most
$p+2$. So all alternative chains $G$ on proper extensions
exist by cones and dimension, unchanged where there is no
addition.

Compare with the original chains $F_\sigma$ on proper extensions
by constructing $(d+1)$-chains $H_\sigma$ with
$$
       \partial H_\sigma=F_\sigma+G_\sigma+
                             \sum_{\rho\gtrdot\sigma} H_\rho .
$$
Use the enlarged lists together with the original symbols.
The right side is a cycle by cancellation. Use zero on unchanged
faces. Where an addition occurs, the same unequal-list checks
apply at $a+b\le1$. At $a+b=2,3$ any $\beta$ gives a cone.
Otherwise even counting $\alpha$ the number in equal lists is
at most $d$, so the $d$-cycle is zero. At the original cell the
alternative boundary sum vanishes by dimension since it uses
only $D$. Summing the comparison formula at the immediate
enlargements gives a filling of the original boundary, because
the further sums cancel in pairs. All ordinary additions lie
in $D$, so the filling is allowed.

## The last local replacement

At $(2,3)$, write the sides as $E,T$ and the common list of
size $p+2$ as $D$. Every $\gamma$ introduced at
$(1,2)$ points toward $E$ by our rule, since the fixed
deficit-two side cannot be $E$. It remains to remove the
introductions at $(1,1)$, using the [second local replacement](four-marks.md#removing-the-signs-from-two-triples).

At one such introduction $A,B$ extending $E,T$, write $C$
for the common $p$ names. The list $K=K(B)$ misses part of
$D$. Indeed (3) gives a full $Y\supset B$ with $V_j(Y)$
avoiding $K$ for $j\ne1$, but meeting $D$ by the opposite
$K_j(E)$. Choose $d(K)\in D\setminus K$ once per list.
It is one of the two names of $D\setminus C$. Replace this
introduction by the sign toward $E$ of the **other** name
of $D\setminus C$. Pass this addition down as usual, keeping
the original rules everywhere else, including the signs at
$(1,2)$ as originally computed.

At every proper extension affected by this replacement the
enlarged ordinary lists differ. With $A$ fixed, the list
off $A$ remains $C$ and the added name lies outside it.
Otherwise the extension is $(E,B_0)$ with $B_0$ containing
a deficit-two set $F$. Every contribution reaching this face
has $K=K_1(F)$ by constancy on $B$. The list off $B_0$ lies
in $K$ before additions and still misses $d(K)$ afterwards,
while the list off $E$ is $D$. Thus both the alternative chains
and the comparison chains in the preceding formula exist by
coning on affected proper extensions, with the original chains
and zero comparisons elsewhere. At $(E,T)$ itself the added
names lie in $D$ and any remaining $\gamma$ has just one
sign, so the alternative boundary bounds by coning or dimension.
Adding the comparisons gives the required original filling.

This completes the equivariant chains. Under failure of (1)
even at the empty set, the ordinary names and the three symbols
total fewer than $m$. The [alternating count](rainbow-pairs.md#counting-interlacing-pairs)
therefore gives the desired contradiction.

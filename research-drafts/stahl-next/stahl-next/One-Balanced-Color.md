# One balanced color suffices, even across a transfer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Assume only the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
on a proper partial three-coloring of five-sets on twelve points.
Consider a crossing $C=A+x,D=B+x$ with representatives
$t_1,t_2,t_3$ of the three colors, as in
[one crossing](One-Crossing.md#only-the-two-incident-components).
Write $P_l(C)$ for the exterior class of color $l$ at $C$.

**There are at least 90 misses if for a single color $k$**
$$
                   |P_k(C)|=|P_k(D)|\ge2                       \tag{1}
$$
**and neither incident swap component has a partial list of
color $k$.** Here the lists include all missed exchanges.
The two components may have different partial colors, and
there is no condition on other crossings, inactive misses
or general six-set coverage.

In particular suppose there is a closed walk of swaps and
crossings, with an odd number of crossings, on which one
color is never a partial color in the visited swap components.
If that color has exterior size at least two anywhere on the
walk, there are at least 90 misses. In fact its size then
satisfies (1) on every crossing, as proved below.

## The fixed layer

We first explain the local form used in the proof. For a
crossing where $k$ is eligible in both swap components
(no partial list of that color), set
$$
             K=P_k(C)\cup P_k(D),\qquad U=\text{ground}\setminus K.
$$
The two classes meet exactly in $t_k$. The support of $k$
in both components is $K$, and its full layer in each occurs
independently of the other factors. This is the
[two fixed blocks argument](Balanced-Crossings.md#two-fixed-blocks)
applied only to $k$. To see that the exceptional colors may
differ, here are the points needed for that argument.

* Neither list on deleting $x$ meets color $k$, since each
  list avoids the representatives. Thus $P_k(D)-t_k$ consists
  precisely of $z\in C$ with $B+z$ of color $k$. These all
  swap to $t_k$. No other $z$ in $C$ has a list of color $k$:
  it would be full, forcing $B+z$ inactive with extension
  color $k$ at $D$ by the
  [rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
  This contradicts the list on deleting $x$ at $D$.
  This also proves equality of supports by
  [eligibility](Swap-Shadows.md#proof).
* Change $t_k$ to any other point of $P_k(C)$, keeping $C$.
  The new opposite miss $D'$ is active and adjacent to $D$.
  The same argument applies there since $k$ remains eligible.
  Thus the representative may exchange places with any point
  of $K$ on that side, and symmetrically on the other.
  This realizes every distribution in $K$ while keeping the
  two remaining representatives and all points off $K$ fixed.

Consequently along the walk in the theorem, $K$ is fixed and
the exterior size $s$ of color $k$ changes to $|K|+1-s$
on crossing. An odd number of crossings gives (1) if the
size is ever at least two.

Under (1) put $|K|=2b+1$ and $|U|=2m+1$, so $b+m=5$,
$b\ge1$, and $m\ge1$ since $x\in U$.
Let $X=C\cap U$, $Y=D\cap U$. They are $m$-sets meeting
at $x$. For every $b$-set $P$ in $K$, $X\cup P$ and
$Y\cup P$ are active. Their exterior colors on $U$ are
independent of $P$ and use just the two colors other than
$k$, by [adjacency](Partial-Lists.md#moving-a-representative).
Also
$$
        (X-z)\cup Q \text{ has color } k
           \quad(z\in X,\quad Q\in\tbinom K{b+1}),             \tag{2}
$$
and likewise for $Y$, by the first bullet applied to the
corresponding distribution. We will only use these conclusions
about $X,Y$ from now on.

## A site of color k on the layer

Consider all sites $W\cup P$ with $W\in\binom Um$ and
$P\in\binom Kb$. If none has color $k$ then the
[odd-split theorem](Odd-Split.md#a-sharp-loss-on-a-single-layer)
already gives 90 misses. Suppose $W\cup P$ does have color $k$.

Then $|W\cap X|\ge2$ by (2) with $Q=K-P$. Also $W-X$
cannot be covered by one representative of each of the two
other exterior colors at $X\cup P$. Indeed the exterior
pair of those representatives would give a site of color
$k$ disjoint from $W\cup P$. In particular $|W\cap X|\le m-2$.
This finishes all $m\le3$, using $X$ alone.

It remains to treat $m=4$, $b=1$. Write $P=\{u\}$.
The restrictions just proved give
$$
 |W\cap X|=|W\cap Y|=2,\qquad
 W-X\text{ has one exterior color }p\text{ at }X,
 \quad W-Y\text{ has one exterior color }q\text{ at }Y.
                                                                  \tag{3}
$$
The two colors may coincide.

## Four opposite pairs of misses

Work by contradiction, assuming at most 89 misses. The proof
in this section uses the conclusion of the
[opposite-class lemma](Layer-Opposite.md#the-lemma) for $X$ only.
It works for any single layer satisfying the hypotheses
there. This gives the implication used in the
[array argument](Triple-Block.md#forcing-rectangles-at-one-active-layer).

Write $W-X=\{a,a'\}$. Choose any $v\in U-X$ of exterior
color different from $p$. For $z\in X-W$, **all three**
extensions by points of $K$ of each of the following two
four-sets are inactive:
$$
                 X-z+a,\qquad U\setminus(X\cup\{a,v\})+z.
                                                                  \tag{4}
$$
The assertion holds also interchanging $a,a'$.

First $(X-z+a)+u$ cannot be active. Its exterior colors would
be the old ones, with $a$ replaced by $z$ in color $p$.
But then one pair of representatives, using $a'$ and $v$,
gives a site of color $k$ disjoint from $W+u$.
A swap $z\to a$ at $X+w$ for any $w\in K$ would give
the same swap at $X+u$ by
[commutation](Partial-Lists.md#propagation-across-other-colors)
with the color $k$ swaps. Thus all three sites fail to be
active. The same holds with $a'$.

Suppose $(X-z+a)+w$ is colored for some $w\in K$.
For this step choose $v$ in the other ordinary class
with $(X-z+v)+w$ colored, as supplied by the opposite-class
lemma. This $v$ may depend on $w,z$. The third exchange is
colored by (2).
Choose $w'\in K$ different from both $w$ and $u$. Using
$a,v$ and the remaining point of $K-\{w,w'\}$ as representatives
at $X+w$, the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
makes
$$
             E=(U\setminus(X\cup\{a,v\}))+z+w'
$$
active. At $E$ the extension color of $a$ is $p$. Both
points of $K-w'$ have extension color $k$, since
$(U\setminus(X\cup\{a,v\}))\cup Q$ has color $k$
for every two-set $Q$ in $K$, by the exterior pair $a,v$
at $X\cup(K-Q)$.

Now $E-a'+a$ is missed by the three-way rule using $a'$
instead of $a$, since $(X-z+a')+w$ is not active.
The second active condition forces $E-a'+w''$ colored $k$
for the point $w''$ of $K-\{w',u\}$. This site is disjoint
from $W+u$, a contradiction. Therefore $(X-z+a)+w$ is
inactive for all $w$. The second active condition now gives
$(X-z+v)+w$ colored for **every** $v$ in the opposite class.
The opposite sites in (4) are then
inactive too, by the same three-way rule with arbitrary
distributions of $K$. This proves (4).

## The possible four-set is unique

Let $t,t'$ be the two points of $U$ outside $X\cup Y$.
They represent the two non-$k$ colors. Fix any original
crossing with its layers, and define
$$
             H_X=\{z\in X-x:B+z\text{ is inactive}\},
       \qquad H_Y=\{w\in Y-x:A+w\text{ is inactive}\}.
$$

If $x\in W$ then exactly one of $t,t'$ is in $W$, say $t$.
Thus $p=q$ is the color of $t$. At $X$ the one point of
$(Y-x)\cap W$ has color $p$ by (3). For each $w\in Y-W$,
(4) at $Y$ with added point $t$ gives an inactive replacement
and hence an inactive $A+w$. Its extension color at $C$
is $p$ by the rainbow four-set lemma at $A$. Thus all of
$Y-x$ has color $p$ at $X$, and symmetrically all of $X-x$
has color $p$ at $Y$. We have the
[two anchors](One-Crossing.md#anchors-and-their-neighborhoods)
with blocks $K$, the singleton $\{t'\}$ and the remaining
eight points. That theorem gives 90.

Suppose $x\notin W$. The four points of $W$ then split
two on $X-x$ and two on $Y-x$. Applying (4) at $Y$ with
$z=x$ gives $W\cap X\subseteq H_X$. Similarly
$W\cap Y\subseteq H_Y$. All of $H_X$ has extension color
$q$ at $D$, since on deleting $x$ it includes the two points
in $W\cap X$. For the one remaining point $z$ of $X-x$,
(4) gives a nonempty list of color $p$ at $C$.

* If $p=q$, this last $z$ also has extension color $p$ at
  $D$. Indeed $B+z$ either is missed, giving the color by
  the list on deleting $x$ at $D$, or is colored $p$ by
  the three-way rule. By symmetry we again have two anchors
  with blocks $K$, a singleton and the remaining eight points.
* If $p\ne q$, this $z$ cannot lie in $H_X$. Otherwise the
  rainbow four-set lemma at $B$ makes its extension color
  $p$ at $D$, contradicting $q$. Symmetrically the remaining
  point on $Y-x$ cannot lie in $H_Y$.

Thus unless we already have 90, **every** site of color $k$
on the layer uses the same four-set $W=H_X\cup H_Y$.
There are at most three such sites.

## Paying for those three sites

Use the [random embedding](Odd-Split.md#a-random-embedding)
of the four-sets of $U$ into this layer, adding a point of
$K$ by a disjointness-preserving map followed by a uniform
permutation of $K$. Pull back the two colors other than $k$.

With $v$ fixed, the two choices of $z$ and two choices of
$a$ in (4) give **four distinct complementary pairs** in
$U-v$ missed on both sides, for every embedding. Indeed
their first sides are distinct and contain three points of
$X$, whereas the other sides contain one. The
[weighted outer-pair inequality](Weighted-Outer.md#a-weighted-inequality-at-rank-four)
therefore gives at least 32 uncolored four-sets on $U$.
Averaging, the layer has at least 96 sites missed or of
color $k$. Subtracting three leaves at least 93 misses
in this last case. This proves the theorem.

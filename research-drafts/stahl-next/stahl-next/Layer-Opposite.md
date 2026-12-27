# The other ordinary class at an active layer

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The lemma

Use the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
and the [single active layer hypotheses](Triple-Block.md#the-result)
at rank $m=4$. Thus the points are $U,K$ of sizes nine and three.
The four-set $X$ in $U$ has $X+w$ active for every $w\in K$,
with exterior color 3 precisely on $K-w$. Also
$$
              (X-z)\cup Q\text{ has color 3 for every }
                 z\in X,\quad Q\in\binom K2.                  \tag{1}
$$

Assume at most 89 misses. If $W+u$ has color 3 for
$W\in\binom U4$, $u\in K$, then $W-X$ consists of two points
of one exterior color, by the
[single-side test](One-Balanced-Color.md#a-site-of-color-k-on-the-layer).
For every $z\in X-W$ and $w\in K$ **there is some point $v$
of the other ordinary exterior color with $(X-z+v)+w$
colored**.

This is the extra step needed for the
[four-pair argument](One-Balanced-Color.md#four-opposite-pairs-of-misses).
We first prove the lemma for class sizes $3,2$, then use the
[array argument](Triple-Block.md#forcing-rectangles-at-one-active-layer)
under the lemma's conclusion just for these sizes.
Finally we prove the lemma for sizes $4,1$. This order
avoids assuming the layer theorem in its own proof.

## Class sizes three and two

Write $W-X=\{a,a'\}$ and let $p$ be their exterior color.
Here is a finite verification, needed even when the exchange
to $a$ is colored. In that case the active conditions alone
do not immediately rule out a whole missed row in the
opposite class. Use the [partial coloring formula](aligned_triple.py)
with inactive degree parameter `None` and discard all clauses
requiring a six-set to be nonblank. This is exactly the formula
`original` of [the layer check](triple_block.py) with hole set
$\{X\}$. It includes at most 89 misses. The only imposed
layer data are the three active $X+w$, their exterior colors
and (1). All are necessary by the hypotheses on $X$.
The remaining general clauses hold by properness, the
definition of activity and the two active conditions.

Normalize $p=1$. In point masks put $X=480$,
$K=512+1024+2048$, and take class 1 to be the first $d$
points in the low five bits, $d=2,3$. Permutations within
these classes, $X$ and $K$ allow $a,a'=1,2$, $W=1+2+128+256$,
$z=32$, $w=512$, and $u=512$ or $1024$. The
[generator](layer_exchange.py) requires color 3 on $W+u$
and a miss on every $(X-z+v)+w$ with $v$ in class 2.
All four formulas are unsatisfiable. The entries count
inferences checked with [ordered RUP](square_rup.cpp) on
the output of CaDiCaL 2.1.2.

| $d$ | $u=w$ | $u\ne w$ |
|---:|---:|---:|
| 2 | 71,120 | 65,700 |
| 3 | 56,463 | 61,277 |

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B layer_exchange.py --checker /tmp/square_rup
~~~

Thus the lemma holds for any layer of class sizes $3,2$.
By the array argument there is no such layer in our
counterexample. We may therefore assume that the exterior
partition of $U-X$ consists of a four-set $P$ of color 1
and a single point $v$ of color 2. Write $W=Y\cup L$
with $Y\subset X,L\subset P$, each of size two.

## A swap reducing the overlap

Write $Y=\{y,y'\}$.
Suppose $t$ is an ordinary exterior point outside $W$ and
the swap $y\to t$ is active at some $X+w$.
Then, **for all $w$**, deleting $y'$ at $X+w$ and adding $t$
gives a colored site, while adding any point of the opposite
ordinary color gives an inactive miss.

Indeed the swap persists for every $w$ by
[commutation](Partial-Lists.md#propagation-across-other-colors).
Put $X'=X-y+t$. At $X'+w$ the exterior colors are retained
with $y$ in place of $t$. Now $(X'-y')\cup(K-u)$ is
disjoint from $W+u$, so must be missed. At $X'+w$ with $w\ne u$,
the list of missed exchanges for $y'$ thus meets color 3.
It is full in color 3 since a partial list would propagate
across the inverse swap, contradicting the hypotheses at $X+w$.
Using both choices $w\ne u$ shows this for every $w$.
All these exchanges are inactive, since an active one would
commute with the inverse swap. Consequently the exchange to $y$
is colored, which is the first claim. In the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
use $y$ at $X'+w$ and $t$ at $X+w$, with the other two
representatives unchanged. The opposite extension by $y'$
is the same and inactive on both sides. At $X+w$ the
exchange to the color-3 representative is colored, so the
exchange to the other ordinary representative must be inactive,
as claimed.

## A crossing from this layer

Suppose the lemma fails. Write $S_{za}=X-z+a$,
$T_z=X-z+v$ and $D_{za}=P-a+z$ for $a\in P$, $z\in X$.
At least one $T_z+w$ is missed with $z\notin Y$.
For any $w,r\in K$ different, the statuses of
$S_{za}+w,T_z+w$ determine that of $D_{za}+r$
by the three-way rule.

| $S_{za}+w$ | $T_z+w$ | $D_{za}+r$ |
|---|---|---|
| 1 | 2 | Active |
| Active | 2 | 1 |
| 1 | Active | 2 |
| Inactive | 2 | Inactive |
| 1 | Inactive | Inactive |

Here the third exchange is colored by (1).
In particular the last column does not depend on $r$,
since any two values admit a common $w$.

Suppose $D=D_{za}$ gives an active third column. At any
$D+r$ the extension colors of $a,v$ are 1 and 2 by the
crossing. Both points of $K-r$ have color 3 since
$(P-a)\cup Q$ has color 3 for each $Q\in\binom K2$
by the exterior pair $a,v$ at the matching $X+w$.
Moreover $(D-b)\cup Q$ has color 3 for every $b\in D$.
For $b=z$ this was just seen. Otherwise if the site were
missed, take $r\in Q$ and use representatives $a,v$ and
the other point of $Q$ at $D+r$. They avoid the missed
list on deleting $z$. The missed exchange for $b$ to the
last representative gives $b$ extension color 3 at the
opposite active site $X+w$ by
[moving a representative](Partial-Lists.md#moving-a-representative).
This contradicts $b\in P$.

We must account for the possibility that some
$y\in X-z$ has extension color 3 at $D+r$.
In that case $D_{ya}+r$ is active. The colored outcomes
in the table use only 1 and 2, and if inactive the
[rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
gives the color of the responsible ordinary exchange,
again 1 or 2. Since $y$ lies in the missed list on deleting
$z$ at $D+r$, this list uses only color 3. Thus every row
in the last column of the table, at this fixed $a$, is
active or colored. The active rows form a set $G$ containing
$y,z$. At any active row $z'$ all of $G-z'$ has extension
color 3 by adjacency. These facts hold for every $r$.

This alternative is excluded by the [extra-class test](layer_extra.py).
Take $z_0$ with $T_{z_0}+w$ missed and $z_0\notin Y$.
In the table this gives color 2 at row $z_0$ and
$T_{z_0}$ active above every point of $K$. Normalize
$z_0=32$, $Y=128+256$, $L=1+2$, $u=512$, and
$a=1$ or $4$. Among rows other than $32$ either all
are active or one is colored, which can be $64$ or
$256$, in either color. The two formulas use these five
options, imposing the table entries and the forced layer
data just proved, including (1) for each active row.

With this alternative excluded, the exterior class of
color 3 at $D+r$ is exactly $K-r$.
We have proved the same layer hypotheses for $D$, so
the ordinary classes there have sizes $4,1$ by the
three-and-two case. Choose $w$ with a missed $T_{z_0}+w$,
$z_0\notin Y$. Then $z_0\ne z$ and its extension color
at $D+r$ is 2 by the table and the
[rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
This holds at all three $D+r$ by adjacency. Thus 1 is
the singleton class there, with point $a$. The single-side
test at $D$ gives $a\notin W$ and $|D\cap W|=2$, hence
$z\notin W$.

In particular $z$ is the unique point of $X-Y$ other than
$z_0$. Every $T_y+w$ for $y\in Y$ is missed. Otherwise
$S_{ya}+w$ could not be missed, since a miss would give
$y$ color 1 at $D+r$ by the same reasoning. But then
$D_{ya}$ gives a crossing, contrary to the conclusion just
proved that a crossing uses a row outside $Y$.
These missed $T_y+w$ are inactive by the swap argument
above, since an active swap would make the other row
of $Y$ colored at $v$.

By symmetry take $w=512$, $z_0=32$, $z=64$,
$Y=128+256$, $L=1+2$, $a=4$. In row $z$ the sites
$S_{zb}+w$, $b\in L$, are inactive. An active swap
would create an active site overlapping $W$ in three
ordinary points, contrary to the exterior-pair argument
using the remaining point of $L$ and $v$. A colored
site would give a crossing with a column in $L$.
The crossing formula below excludes these data.

## Terminal rows

We may now assume there is no active third column.
For each $z$ there are only the following types of row.

* Type $A$ has $T_z+w$ active for every $w$. In all four
  columns the first and third entries are 1 and 2.
* Type $B$ has $T_z+w$ inactive for some $w$.
  Every entry in the third column is inactive. For
  each $w$ either $T_z+w$ is inactive and all
  $S_{za}+w$ have color 1, or $T_z+w$ has color 2
  and all $S_{za}+w$ are inactive.
* Type $F$ for $F\subseteq P$ has $T_z+w$ of color 2
  throughout. For $a\in F$ the first entry is active
  and the third is 1. For $a\notin F$ both are inactive.

This follows immediately from the uniformity of the third
entry in $r$ and the table. At least one row outside the
pair $Y$ has type $A$ or $B$, since we are assuming a
failure of the lemma.

For **every** possible site $Y'\cup L'+u'$ of color 3 on
this layer, use these restrictions on its two pairs.

* If $z\notin Y'$ has type $F$, then $F\cap L'=\varnothing$.
  Otherwise a swap puts three points of that site in a new
  active four-set. Its exterior pair consisting of the remaining
  point of $L'$ and $v$ contradicts properness, using the
  active extension by $u'$.
* If $y\in Y'$ has type $A$, the other point of $Y'$ has
  type $F=\varnothing$. If $y$ has type $F$ with
  $F-L'\ne\varnothing$, the other point has type $B$.
  Apply the swap reducing the overlap, first with $t=v$,
  then with any $t\in F-L'$.

Keep all allowed $Y'\cup L'$ in a list. We need one witness
in the list leaving a type $A$ or $B$ row outside its pair
in $X$. For tests on the original twelve points we may take
this witness above $512$. Within groups of identical rows
it uses an initial segment, and similarly among columns
with identical membership in all sets $F$. This uses
permutations preserving the row data.

## Nine-point verification

Choose two fixed distinct points $x_1,x_2\in X$. Classify a
four-set of $U$ by the first of these it contains, with a
third class if it contains neither. This last class is
intersecting since the remaining seven points cannot support
two disjoint four-sets. Assign the classes bijectively to
the three points of $K$, and extend each four-set by the
assigned point. This preserves disjointness. Moreover for
each fixed row $z$ all of $S_{za}$ and $T_z$ use the same
assigned point, as required in type $B$.

Use a partial two-coloring on these 126 four-sets, keeping
colors 1 and 2. Charge one for an uncolored site unless
it is on the allowed list and assigned the third color.
On that list disjointness is exactly complementation in
$X\cup P$, and two complementary four-sets cannot both get
the third color. These requirements hold in the actual
projection, with cost its number of original misses.

Impose the row data, treating active and inactive entries
as ordinary misses, and require $X$ missed. For each
$H=X$ or four-set reached by one active swap in the table,
impose also the following. The two exterior classes in
$U-H$ are known by adjacency. For any $a\in U-H$,
$U-H-a$ must have the opposite ordinary color, by the
exterior pair consisting of $a$ and one color-3 representative
at a suitable active extension of $H$. And $H-z+a$, $z\in H$,
cannot have this opposite color by the extension palette.

If these requirements exclude cost at most 29, averaging
over the six assignments of classes gives at least 90
original misses on the layer. For the other profiles use
the original twelve points with at most 89 misses, imposing
the exact row data and the disjunction of witnesses described
above.

## Verification of the four-and-one case

The [terminal generator](layer_terminal.py) takes four sorted
row symbols, coding $A,B$ by $-2,-1$ and each $F$ by its
four-bit mask. It requires a negative row and identifies
permutations of $P$ followed by sorting. Of 265 profiles,
169 lack an allowed witness. For the remaining 96, the
generator uses 79 nine-point formulas and 17 original
twelve-point formulas. In each latter formula the disjunction
of witnesses is nonempty. The two crossing tests above also
use the original formula. All original formulas include the
root hypotheses recorded in the three-and-two case.

The nine-point encoding uses a zero symbol for an absent
ordinary color. On the allowed list, a zero forces a loss
or a third-color indicator. Complementary sites cannot both
have the indicator. Elsewhere zero directly costs one. All
fixed holes are charged in advance.

For profile 150 all rows have type $B$. The base $X$ and
the four-sets $D_{za}$ have $3+48$ misses above them.
For each $z,w$ either $T_z+w$ is missed or all four
$S_{za}+w$ are missed instead. Thus these sites together
with the base and the $D_{za}$ cost $63+3b$, where $b$
counts colored $T_z+w$. A supplementary counter requires
$3b$ plus the number of other misses to be at most 26.
It uses three copies of each corresponding color-2 indicator.

Replay with the same checker as above.

~~~sh
leancap-run python3 -B layer_extra.py --checker /tmp/square_rup
leancap-run python3 -B layer_terminal.py --checker /tmp/square_rup
~~~

| Test | Cases | RUP inferences |
|---|---:|---:|
| Extra exterior color 3 | 2 | 3,202 + 8,590 |
| Crossing without the extra color | 1 | 5,250 |
| Terminal, nine points | 79 | 56,061 |
| Terminal, twelve points | 17 | 1,051,468 |

All these tests are unsatisfiable. This proves the
opposite-class lemma in its last case and completes the
proof.

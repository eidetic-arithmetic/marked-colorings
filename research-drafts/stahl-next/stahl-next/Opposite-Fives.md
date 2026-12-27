# A crossing with opposite five-point classes

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The last profile

Consider a crossing under the
[two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
with exterior sizes $(5,1,1)$ at one end and $(1,5,1)$ at
the other. These are the remaining sizes in the
[reduction of crossing profiles](Single-Tip.md#reduction-to-opposite-five-point-classes).
Write $k$ for the common singleton of color 3 and $U$ for
the eleven points off $k$. Colors 1 and 2 can be used as
the respective exceptional colors. Indeed the other two
classes are singletons in their respective swap components.

**There are at least 90 misses.** Hence this holds under
the two active conditions whenever there is any crossing.
Equivalently, below 90 misses, at every active miss and
on deleting any one point, the entire exterior class of
one color gives missed exchanges. Indeed otherwise a
transversal avoiding all the missed exchanges at that
deletion would give a crossing by the three-way rule.
This requires no hypothesis on the inactive misses.

We use the
[moving block](Moving-Block.md#redistributing-the-block)
at the crossing, and a second argument that prices losses
on 600 sites by a graph on 100 vertices. The graph is the
direct product of the two disjointness graphs on pairs
of five points. An edge supports two complementary pairs
of sites as well as their extensions. We redistribute
integer costs between edges and vertices while preserving
the cost of **every** state assignment. Hence independent
local minima give a lower bound without an integrality
assumption on any linear program.

## Moving both single representatives

Use the notation $Z_C,H_C,R_{C,i}$ of
[the moving block theorem](Moving-Block.md#a-transfer-with-inactive-exchanges-allowed).
With representatives $i,j$ of colors 1,2 and common point $x$,
partition $U$ into
$$
  M=Z_C\cup Z_D,\qquad L=H_C,\quad R=H_D,\qquad
  J=R_{C,2}+j,\quad I=R_{D,1}+i.
$$
There are no other colored rows, since the exterior classes
at the opposite ends in those colors are singletons. Write
$u=|Z_C|, a=|L|, w=|Z_D|, b=|R|$. The block sizes in order are
$$
                 u+w-1,\quad a,\quad b,\quad 6-u-a,\quad 6-w-b.
$$
Allow $u,w\ge1$, $a,b\ge0$, $u+a,w+b\le5$ and
$(u,a)\le(w,b)$ by reversal. This gives 120 profiles.

Every distribution of $M$ is realized, as in the moving
block theorem. Additionally we can choose $j\in J,i\in I$
arbitrarily and independently. Indeed for $y\in R_{C,2}$
there is an active swap $C\to C-y+j$. From $D$ use $y$
instead of $j$ as representative. It is in its exterior class
of color 2 and the list for deleting $x$ avoids it since
$B+y$ has color 2, where $D=B+x$. Thus we have a new
crossing, with the four-set $B$ unchanged. All the $C$-side
statuses are immediate. On the $D$ side, for each row of
$Z_D$ the list agrees with the list for $x$ by
[synchronization](Moving-Block.md#synchronizing-the-lists).
The remaining rows have list color 1, since the original
representative of color 1 gave an active or inactive
exchange in them. They keep their statuses by the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
The same argument exchanges $i$ with any other point of $I$.

## Forced data and a color-3 test

Consequently for every $u$-set $Z$ of $M$ and every $j\in J$,
we have the active site and exterior class
$$
            C=Z\cup L\cup(J-j),\qquad P=(M-Z)\cup I\cup R
$$
with $P$ of color 1 and singletons $j,k$ of colors 2,3.
All exchanges from $C$ to $k$ have color 3 by the
[fixed-layer proof](One-Balanced-Color.md#the-fixed-layer).
For $y\in P$ the sites $P,P-y+j,P-y+k$ have colors
$1,2,3$ by the exterior pairs.

For $z\in C$, the exchanges $C-z+j,C-z+y$ have the
following statuses.

| $z$ | To $j$ | To $y\in I$ | To $y\in R$ | To $y\in M-Z$ |
|---|---|---|---|---|
| $Z$ | 2 | 1 | Inactive | Active |
| $L$ | Inactive | 1 | 1 | 1 |
| $J-j$ | Active | 1 | 1 | 1 |

In the first row take $z$ as the common point and $y$
as the representative if $y\in I$. The other possibilities
are the $H_D$ and $Z_D-z$ rows on the opposite side.
In the second and third rows use the three-way rule and
the restriction that all missed exchanges on the row
use one exterior color. Determine $P-y+z$ by the same
three-way rule. Impose all of these facts also after
interchanging sides and colors 1 and 2.

Consider an ordinary site $W\subset U$ of color 3.
For every such $C$, its intersection with $W$ has size
two or three by the color-3 sites already forced. In fact
it meets $C$ and $P$ in at least two points each. If
$|C\cap W|=3$, then $j\notin W$. If also $Z-W$ is nonempty,
then
$$
                              W-C\subseteq R.                 \tag{1}
$$
To prove this take $z\in Z-W$ and write $W-C=\{y,y'\}$.
The exchange $C-z+y$ cannot be active. Its exterior pair
$y',j$ would then give a site of color 3 disjoint from
$W$. Similarly $C-z+y'$ is not active. If the first
exchange were colored, the representatives $y,j,k$ would
all give colored exchanges in row $z$ by the table.
Hence $E=P-y+z$ would be active. The site $E-y'+y$
is missed by the three-way rule with $y'$ in place of
$y$. Since $y,k$ have distinct extension colors at $E$,
$E-y'+k$ has color 3. This is disjoint from $W$.
Thus the two exchanges are inactive, proving (1).

Discard profiles with incompatible forced statuses, at
least 90 forced misses, or fewer than 11 possibilities
for $W$. The last test uses the
[eleven-point theorem](Opposite-Shifts.md#theorem), since
the first two colors miss at least 100 sites off $k$.

## Six hundred sites on one graph

At the original distribution let $H=(C-x)+j$, so
$U=H\sqcup P\sqcup\{x\}$. The vertices are pairs
$(A,B)$ with $A\in\binom H2$, $B\in\binom P2$.
Join $(A,B)$ to $(A',B')$ if both coordinate pairs
are disjoint. Each vertex has degree 9. Its state is
the ordered pair of statuses, with 0 denoting a miss, on
$$
                           A+B+x,\qquad A+B+k.
$$
Here sums of disjoint sets denote their union.

Use both orientations of an edge. In the indicated
orientation take the **complementary** sites in $H\cup P$
$$
                 S=(H-A)+B',\qquad T=A+(P-B').
$$
Also take the following four pairs of extensions by $x,k$
using the four indicated bases:
$$
             (H-A)+i\quad(i\in B'),\qquad
             (P-B')+h\quad(h\in A).
$$
The vertices use 200 sites, the complementary sites range
over another 200 and the extensions over a further 200.

Set a mask of allowed statuses at each site, imposing
forced colors and misses, disallowing each color on
every site disjoint from a forced member, and using the
ordinary color-3 test above. At a four-set base also
discard pairs of different nonzero labels if there is
a forced third label at an extension by another point
of $A$ for the left bases or $B'$ for the right bases, and
the site opposite the three extensions is forced colored
or inactive. Indeed the three extensions would make it
active.

On the edge enforce properness between the two center
states. Require $S,T$ disjoint in colors from one another
and respectively from the first and second centers.
Each of the two left extension pairs must be compatible
with the first center across the indices $x,k$, and
neither extension can use the color of $T$ if colored.
Use the second center and $S$ for the right extension
pairs. Also enforce compatibility across indices between
all left and right pairs. All these constraints are on
disjoint sites.

## Integer prices

Count four units per missed center site on every incident
edge. In each orientation count four units per missed
complementary site and one per missed extension.
Each of the 600 sites has total coefficient 36. Indeed
each center site occurs on nine edges and each complementary
site on nine directed edges. For a fixed left extension,
there are four choices of $B'$ containing $i$, three choices
of the disjoint $B$ and three choices of $A'$ disjoint
from $A$. The right extension count is identical.

For each choice of the two center states minimize the
noncenter costs independently in the two orientations.
Keep the center cost just once. The [table checker](opposite_fives.cpp)
does this by listing the status choices on $S,T$ and,
on each side separately, grouping the two extension pairs
by the color masks used at $x$ and $k$. Only these masks
matter for the constraints across sides. For forbidden
or infeasible entries use a finite penalty of 200, which
does not affect a legal assignment.

Multiply each edge table by 10,000 and initialize each
vertex table to zero. For a vertex state of price $c$
let $l$ be the least entry on the corresponding row or
column of an incident edge. Add $\operatorname{trunc}((c-l)/2)$
to that row or column and subtract it from $c$. These
operations preserve nonnegativity and the total on
every complete assignment. All individual entries are
at most $450\cdot200\cdot10000$ since each is used
in an assignment and all prices remain nonnegative.
Use 15 passes over the edges, or 500 for $(1,4,2,3)$.
No convergence assertion is required.

Sum all the independent table minima and divide by
360,000. Add all forced misses outside the 600 sites.
This is a lower bound on total misses.

## Keeping the extension choices consistent

The last profile $(1,4,1,4)$ has just one active row and
four inactive rows on each side. In this case $J=\{j\}$,
$I=\{i\}$. The forced sites already give 50 misses
outside the 600 sites. These are the ten sites $x$ plus
a four-set of $H$ or $P$, and the forty
$$
             H-h+r\quad(h\in H,r\in R),\qquad
             P-t+l\quad(t\in P,l\in L).
$$

Instead of minimizing independently over the complementary
sites and the extensions, keep four kinds of variables,
each giving two statuses. There are 300 variables in all.

| Kind | Pair of sites | Two distinguishing questions |
|---|---|---|
| 0 | Center for $A,B$, in order $x,k$ | $j\in A$, $i\in B$ |
| 1 | Complementary sites $H-A+B,A+P-B$ | $j\in A$, $i\in B$ |
| 2 | Extensions of $H-A+t$ by $x,k$ | $j\in A$, $t=i$ |
| 3 | Extensions of $P-B+h$ by $x,k$ | $i\in B$, $h=j$ |

Here $t\in P$, $h\in H$. Use the following domains, with
unmentioned choices free.

* For kind 2 the first entry cannot be 3, by comparison
  with $P-t+k$. It must be 1 if $j\in A$, by the colored
  exchanges of $C$. The second entry cannot be 2. Indeed
  there is a disjoint site of color 2 of the form
  $x+(P-\{t,t'\})+h$ with $h\in A$ and $i\in\{t,t'\}$,
  by the exchanges at $D$. Finally if $t=i$ the pair
  cannot be $(2,3)$. For $j\notin A$ the base
  $H-A+i$ can be extended by a point of $A$ in color 1,
  by an exterior pair at $D$. Thus entries 2 and 3 at
  $x,k$ would make an opposite $P-i+h$, $h\in A$,
  active. It is inactive since $A\subset L$.
  For $j\in A$ the claim is immediate. Use the symmetric
  domains for kind 3 with colors 1 and 2 interchanged.
* For kind 0 the second entry cannot be 1 if $j\in A$,
  using the first entry of kind 2 with $t\notin B$.
  It cannot be 2 if $i\in B$, symmetrically.
* For kind 1 the two sites are disjoint, so cannot have
  a common nonzero entry. If $i\in B$ the first must be
  1 or missed. It cannot be 2 by a disjoint first entry
  of kind 3 using $h\in A$, and cannot be 3 since it
  meets $D=x+(P-i)$ in only one point. Similarly if
  $j\in A$ the second must be 2 or missed.

For each **directed** edge keep a table of the legal
assignments to seven variables. They are the two center
variables, the kind-1 variable for $A,B'$, then the
two kind-2 variables for $A$ and the members of $B'$,
and the two kind-3 variables for $B'$ and the members
of $A$. Use the same disjointness tests as above.

A variable's type is its kind and the two answers in
the display. An edge's type is the location of $j$ in
$A,A'$ or neither, and the location of $i$ in $B,B'$
or neither. We use four copies of every directed edge.
Order the last two pairs of variables by putting the
distinguished point first where present, duplicating
this order twice. Where absent, take both orders once
each. The choices for the two pairs are independent.
This makes the set of copies invariant under permutations
of the four undistinguished points in each block.

Thus each variable of a fixed type appears equally often
at any fixed position of a given edge type. The multiplicity
$d$ is the ratio of edge copies to variables of those types.
The variable counts are products of 4 or 6 for a pair with
or without the distinguished point, and 1 or 4 for a
single index equal to or different from that point.
The edge counts are four times a product, one factor per
block, of 12 if the distinguished point lies in one of
the specified pairs and 6 otherwise.

## The final price

Start each variable table with its two-site loss times
$10^6$, and each edge-copy table at zero. Represent each
edge table by a sum of seven one-variable functions,
restricted to legal assignments. Process the nine edge
types in the order in the
[seven-variable checker](opposite_last.cpp).
For the current type record the least legal table value
$l$ for each choice of a position and a state there.
Then process all positions and states, using the current
variable price $c$ and the recorded $l$. Add
$$
          \delta=\operatorname{trunc}
                     \left(\frac{c-18l}{3(d+18)}\right)
$$
to the corresponding entry of the edge function, and
subtract $d\delta$ from the variable price. The multiplicity
calculation shows that every legal assignment retains
its total price. The choice of step and the number of
passes affect the strength of the lower bound. They
need no convergence guarantee.

After 101 passes sum all independent table minima with
their multiplicities. The result is **39,225,840**.
All computations use signed 64-bit integers. The checker
bounds each individual variable and function entry by
$2^{32}$ in absolute value after every update and checks
the existence of each conditional minimum. Thus even the
sum over 3,600 edge copies and 300 variables is in range.
Consequently the 600 sites cost at least 40 misses.
Together with the 50 forced outside this proves the
bound for the last profile.

## Replay

Use [the profile generator](opposite_fives.py) with assertions
enabled. Of the 120 profiles, 21 have incompatible forced
statuses, 15 reach 90 misses by the initial count and
20 have too few color-3 sites off $k$. On 63 profiles
the two-variable tables give at least
$32{,}105{,}554/360{,}000>89$, the minimum occurring at
$(1,3,1,4)$. The seven-variable test handles $(1,4,1,4)$.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra opposite_fives.cpp -o /tmp/opposite_fives
g++ -O3 -std=c++17 -Wall -Wextra opposite_last.cpp -o /tmp/opposite_last
leancap-run python3 -B opposite_fives.py --tables /tmp/opposite_fives --last /tmp/opposite_last
~~~

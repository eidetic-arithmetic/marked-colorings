# Ninety with a single swap color on opposite four-sets

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Partially color the five-sets on twelve points with three colors,
different on disjoint sets. At a miss $C$ label each exterior
pair by the color of the remaining five exterior points,
leaving the pair blank at a miss. A rainbow triangle makes
$C$ active. Assume at every active $C$ that each exterior
vertex sees exactly two labels, and that vertices missing
different labels have a labeled pair. Partition the exterior
points into the classes of their missing labels. Take any
triple $T$ of representatives, one per class. Write $B$
for the four points outside $C\cup T$.

Suppose that for each active $C$ and each $x\in C$, as $T$
varies, **the colored $B+x$ all have the same color**, if
any are colored. Then there are at least 90 misses.

This weakens [the condition on exchanges to active
misses](Active-Row-Closure.md#the-theorem). It allows active
exchanges to several exterior classes. We check explicitly
where the older proof needs changes. All names of components
below are from [positive packing](Positive-Packing.md#which-components-need-a-separate-charge).
Assume at most 89 misses.

## The exchange rule

Fix a four-set $A$ and write $C_t=A+t$. For two active
extensions $C_t,C_u$, the color missed at $u$ in the
exterior of $C_t$ equals the color missed at $t$ in the
exterior of $C_u$. Both are determined by the colored
facets opposite $A+t+u$. Call this color $i$, and write
$J_t,K_t$ for the other two classes, with colors $j,k$.
A point of $J_t$ cannot lie in $K_u$, by comparing the
labels on its pairs with $u$ at $C_t$ and with $t$ at $C_u$.
Likewise $K_t\cap J_u=\varnothing$.

Call the exchange **effective** if both $J_t\cap J_u$
and $K_t\cap K_u$ are nonempty. It then gives a colored
$B+t$ of color $i$ by taking $T$ consisting of $u$ and
one point in each intersection. Conversely if $B+t$ has
color $i$ for representatives $u,v,w$ of colors $i,j,k$
at $C_t$, then $B+t,B+v,B+w$ force $C_u$ active. They
give a rainbow triangle there on $t,v,w$, so $v,w$
are in the two intersections. In particular this exchange
is effective.

Suppose $w\in K_t\cap K_u$ and $v\in J_t-J_u$. Then
$v$ has color $i$ at $C_u$. For $B$ outside $A+t+u+v+w$
the pair $v,w$ at $C_u$ gives color $j$ on $B+t$.
By the converse just proved this gives an effective
exchange from $C_t$ to $C_v$. We obtain the following
consequences.

* Every effective exchange preserves all three classes,
  replacing the exchanged point in its own class. Indeed
  a loss in one class would give a second color on $B+t$,
  and a gain would do the same in reverse.
* At an ineffective exchange with just one intersection
  nonempty, **all points of the other class admit preserving
  exchanges** at this deletion, on each side. This follows
  by taking them for $v$ above.
* At a deletion without any preserving exchanges, an active
  exchange therefore has the disjoint alternative of
  [the earlier proof](Active-Only-Swaps.md#two-alternatives-for-an-active-exchange).
  That is, the two nonswap supports at its ends are disjoint.
  Every substitution to a nonswap class there gives a miss
  since the corresponding extensions have different assigned
  colors at the two ends.

Conversely, if every effective exchange preserves the classes,
two different colors on the $B+t$ would force preserving
exchanges to representatives of both colors at the same
deletion. Choosing those representatives together would
require both colors on one site. Thus the theorem's last
hypothesis is equivalent to preservation at effective
exchanges.

## The reductions to the four source components

We still have the [opposite equivalence](Opposite-Swaps.md#a-single-bit-for-several-representative-triples).
A color on $B+x$ gives an effective exchange to the
representative of that color, hence a preserving exchange.
Every preserving exchange gives the color by the labels
on the other two representatives. Consequently the
[product proof](Pair-Graph-322.md#the-component-and-its-two-lower-bounds)
applies. Indeed preserving swaps of different colors use
different deletions as seen above, and taking the two
representatives together allows the same swaps after
either is performed. This gives the same products,
mandatory sites and matching savings in all three large
types. In particular the exclusion of nontrivial preserving
products of type $322$ still applies.

The [triple cases](Triple-Exterior-Cases.md#proof) use
in addition the fact that any active exchange to the
singleton preserves. This holds because each nonswap
class at the new member must be a nonempty subset of
the old one. Indeed all six points were in the nonswap
classes and a direct change from one to the other is
impossible.

The [opposite-site test](Opposite-Swaps.md#the-finite-test)
also forbids active exchanges from the given products to
the pair outside the lists of forced sites. To justify
this, the two old nonswap classes use five points, so
some intersection survives. If the exchange does not
preserve, an entire nonswap class must admit preserving
exchanges at this deletion. The singleton is fixed in all
six cases of type $421$ in that test. To exchange to all
four points of a four-class requires at least five different
four-classes, so only case 3 needs checking.

Here the four-class runs over the full layer of a five-set
$S$, the pair $P$ and singleton are fixed, and four points
$R$ remain. The members $R+t$ for $t\in S$ and all 80 sites
taking three points of $S$, one of $P$ and one of $R$
are mandatory misses. An ineffective exchange to $u\in P$
losing the four-class must delete $t$, giving $D=R+u$.
The exterior classes there are $S$, the other point
of $P$, and the old singleton. For each $y\in R$ choose
a transversal at $D$, with opposite four-set $B'\subset S$.
If $B'+y$ is missed, it is an extra miss. Otherwise it
forces a missed exchange from $D$ deleting $y$, also extra.
These four extra misses are distinct by their intersections
with $R$, and $D$ is a fifth, impossible.

Thus both finite tests apply unchanged. In
[positive packing](Positive-Packing.md#simultaneous-partners)
the only adjacency test beyond the product conclusions is
between two F components. At an isolated member there is
no preserving exchange at any deletion, so the disjoint
alternative applies. This leaves precisely the same four
possible positive sources E, F, G, H.

## Two adjacent H components

The only possible adjacency between distinct sources
involving E or H is between two H components. Indeed
at an isolated member the nonswap supports of an adjacent
active exchange must be disjoint. A $331$ requires at
least four positions in the nonswap support, and every
large member at least three. Only six are available.
For two H components an exchange between them must
delete a moving point on both sides by the same argument.

Suppose such an adjacency occurs. The two H components
have the same four fixed points $R$, their common part
at the adjacency. Each has two members and 36 mandatory
opposite misses $B+x$ with $x\in R$. These latter families
are disjoint. A common miss would identify the same $x$
and $B$, but the colored extensions of $B$ determine its
component by complementing with three representatives.
The members use all four points of $R$, hence we have
76 distinct mandatory misses.

No other source can occur. Its family of opposite misses
would have size at least 36 and overlap at most 12 with
each of the two displayed families. Indeed an adjacent H
again gives zero overlap. Otherwise use the
[distance bounds](Isolated-Exteriors.md#how-many-large-members-can-coexist)
at a representative of each component, since an H uses
a subfamily of the opposite sets at its representative
and a common $B$ is still excluded. The opposite families
alone thus give at least $72+36-24=84$. If any member
belongs to one of these families a pair of representatives
is at distance four, improving one overlap from at most
12 to at most four. Otherwise the members are extra.
For a third H they give six more misses, and for E, F
or G even the third opposite family already uses at least
40 sites in place of 36.

Of the 72 opposite misses at most 26 can be disqualified
by having a tricolored complementary palette at an
extension. Indeed any such extension must be blank.
It adds another point of $R$, since all other points
give colored extensions of $B$. Thus it uses four further
misses taking two points of $R$, and each extension
disqualifies at most two of the 72. Each of the at most
13 further misses is used at most twice per component.
Its three points off $R$ must complete to a $B$ taking
two points in each triple, with at most two choices.
Thus there are at most 13 such extensions in all.

Each of the remaining 46 or more sites pays 734.
This holds for ordinary inactive sites, and for active
sites by the [capacity estimates](Active-Row-Closure.md#capacity-of-the-other-components)
since every active site here is a crossing from H.
Indeed I, J, K have no such crossings. The only other
possible exceptions are the pair trees with at least
three edges and they too admit
[no such crossing](Active-Row-Closure.md#a-fixed-four-class).
This more than covers the two H charges of 3956 each,
contrary to the required positive total. Thus distinct
H components are never adjacent.

## Applying the row payments

We can now apply [the crossing proof](Active-Row-Closure.md#the-erasures-and-inactive-payments)
in full. For clarity, the reasons its local hypotheses
hold are the following.

* At every fixed deletion in E through H there is no
  preserving swap. Thus only the disjoint alternative
  can arise for active exchanges. In particular at E or H
  the singleton exchange is inactive if missed, and when
  the singleton survives, any missed substitution to a
  triple is inactive. The distinctness of the inactive
  payments uses only that two adjacent sources among E
  and H must be in the same component, just proved.
* At each crossing the opposite component and all the
  survivor counts follow from the opposite equivalence.
  For the ordinary reserve the active exchanges from F
  and G still have disjoint nonswap supports and the same
  possibilities for their types. All erasures use preserving
  swaps, same-class omissions or the indicated substitutions
  to inactive misses.
* The capacity proof uses only the product conclusions,
  the packing of the isolated sources and the description
  of the disjoint alternative at the chosen root.

The total excess is therefore nonpositive. This proves
the theorem.

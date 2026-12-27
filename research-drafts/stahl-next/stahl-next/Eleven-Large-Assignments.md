# Large assignments at an eleven-point obstruction

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Joint counts

Take a minimum-mass first failure at sixteen with five unit marks. Call a
deficient four-set bad if it has no five-extension choice and all its
four-extension choices are small. By the [exterior spectrum](Exterior-Spectrum.md#theorem),
at least fifteen four-sets are bad, at least 25 if there are at least six
small classes, and at least 34 if there are at least seven.

Fix a maximum-degree assignment of the large classes. Write $j$ for the
number of small classes, $r$ for the number of surplus assignments, and
$b=j+r-7$ for the number of unpaid marks. The $o$ ordinary assignments
are surplus and are at distinct points. The [eleven-point profile](Five-Lift-Eleven.md#theorem)
of a bad $X$ has double point $d$, remaining point $v\in Y\setminus P$,
and singleton counts $s_d=0$, $s_u=e_u$ in $P-d$, and $s_v=1+e_v$.
The three row classes are small.

Use the [large-center rules](Five-Lift-Skip.md#theorem). A large class
assigned in $X$ must be absent on $Y$. A large class assigned outside $X$
that is present on $Y$ must be a singleton at its center, except that
one large empty-core family can be assigned at $d$. A large class that
is absent with its center outside $X$ determines $X$ uniquely. Call
such $X$ exceptional. There are at most $12-j$ exceptional bad four-sets.

For any other bad $X$, let $m_X$ be the number of surplus assignments
at marked points of $X$ and $o_X$ the number of ordinary centers in $X$.
Let $b_X$ count the unpaid marks of $X$. Since there are exactly $e(X)$
absent colors, counting the large colors assigned at points of $X$ gives
$$
                         m_X+o_X\le b_X .
$$
Outside $X$, at most one surplus assignment can remain, and it is then
at $v$. Indeed an ordinary center in $P-d$ cannot be a singleton,
and a marked point there has room for just its one reserved class.
The point $d$ can have at most the one assigned empty-core class, hence
no surplus. An ordinary $v$ has one singleton slot. A marked $v$ has
two slots, so at most one surplus after its reservation. In particular
$$
                       r-1\le m_X+o_X\le b_X .
$$

These counts exclude $r=3$ throughout. At $j=5$ we have $b=1$, so
there are no nonexceptional bad four-sets. At $j=6$ we have $b=2$ and
the three excess centers are distinct. A nonexceptional bad $X$ must
contain two excess centers and both unpaid marks, giving at most three
choices for $X$. At $j=7$ we have $b=3$, so $X$ again contains two
excess centers and two unpaid marks, giving at most nine choices.
In each case adding the at most $12-j$ exceptional four-sets still
falls short of the required count. The other values of $j$ at $r=3$
are already excluded by [trace completion](Trace-Completion.md#consequences-at-five-and-six-units).
In particular $j=5$ is impossible, since $j+r\ge8$.

If $j=6$, then $r=2$ and $b=1$. Every nonexceptional bad $X$ contains
the unique unpaid mark. The point $d$ is consequently paid, so the
one large empty-core family at $d$ is present. All five other large
classes exhaust the absent and singleton slots. If $v$ is marked, two
of the large classes are singleton at $v$. If $v$ is ordinary, it is
an ordinary excess center and the marked excess center lies in $X$.
There is at most one ordinary excess in this case by the
[five-unit bills](distinct_leaf_centers.py). For $e(X)=4$ there are at
most three such $X$, since the four marked points must include the
unpaid mark and the marked excess center. For $e(X)\le3$ there is at
least one marked singleton in $P-d$.

More generally, if the empty-core family at $d$ is small, then $d$ is
unpaid and $b_X\le b-1$. The count forces $j\ge7$. At $j=7$ it forces
equality and locates one surplus assignment at $v$.

## Original exceptions at the double point

If the ordinary name centered at $d$ is large, **every original exception
at $d$ meets $P$ in at least three points**.

Let $E$ be an original exception. If $E$ meets $P$ in at most one
point, omit that point, or any $y\ne d$ if its intersection is empty.
Every full choice through $d$ misses $E$. The off-center list has at
most four sites or is covered by a four-set with one outlier, by the
[large-list restriction](Lower-Five.md#testing-a-fourth-center).
The [Skip test](Five-Lift-Skip.md#short-lists-missed-by-a-matching)
then supplies a row-hitting matching on $P-y$ with no occurrence of this
ordinary name, contradicting [the four-name requirement](Five-Lift-Eleven.md#theorem).

If $E\cap P=\{y,z\}$, omit $y$ and prescribe the pair $d,z$. A full
choice using $d$ again misses $E$. **Any two other sites can be hidden**
while keeping that fixed pair and an internal pair in each row. In fact
there are five representative ordered types of $(y,z)$, with $y$ and
$z$ in the same one of the first two rows, in different first rows, in a
first row and the third, in the third and a first, or both in the third.
The [fixed-edge replay](eleven_large_assignments.py) gives respectively
45, 15, 9, 27, 9 matchings. Every individual site is hit on at least
33, 9, 5, 19, 5 matchings. Each number is a strict majority of its pool,
so the sets of matchings hitting two prescribed sites have nonempty
intersection.

For at most four original exceptions, if one omission leaves three
other exceptions, all three contain $z$, since they intersect $E$ and
are wholly in $P-y$. Omitting $z$ instead destroys all three. In either
case choose a direction with at most two surviving sites. With five or
more original exceptions, all but at most one extend one four-set $B$.
If $B$ meets $\{y,z\}$, omit a point of that intersection. Otherwise
any surviving extension must have tip $z$, since it meets $E$ but
avoids $y$ and lies in $P$. There are again at most two sites, including
the possible outlier. Hitting them in the fixed-edge pool contradicts
the four-name requirement.

## Comparing two bad four-sets

Let bad four-sets $X,X'$ have the same marked part, and write
$t=|X'\setminus X|\in\{1,2\}$. For the following charge comparison
assume that no row color at one set is absent at the other. This holds
in particular at $j=6$ for two nonexceptional sets, since all absent
colors there are large and the row colors are small.
On the common ground $Y\cap Y'$ of
size $12-t$, a row color from either pattern has at most $8-t$ members.
They must extend its four-element core if that core survives. At least
$e(X)$ colors are absent. Summing demand gives charge room at most
$$
                7\binom{11-t}{4}-\binom{12-t}{5}.
$$
This is 1008 at $t=1$ and 630 at $t=2$. Each distinct row color
charges at least 203 or 120 respectively. Therefore adjacent bad
four-sets with the same marks share at least two row colors, and pairs
at distance two share at least one. If the absent palettes differ by
at least one name, subtract the star size on the common ground. The
adjacent row sets are then identical, and those at distance two share
at least two row colors.

There is a stronger adjacency constraint when $j=6$. Take two
nonexceptional bad sets with the same marks differing at one ordinary
point $b\in X\setminus X'$. No color that is a row on $Y$ can be an
ordinary name on $Y'$. Otherwise omit $b$ when it is in $P'$ and omit
any point of $P'-d'$ when $b=v'\notin P'$. Then every full choice
avoids all of $X$. To use the proposed name, a choice must contain
its four-core $R$ on $Y$. If $R$ is contained in the matching ground,
it meets one of the three new rows at least twice, since they cover
that ground. Use the shared edge, then one private pair in each of
the other two rows. If $R$ is not contained in the matching ground,
any row-hitting matching suffices. This contradicts the requirement
that every such matching sees all four ordinary names. As the six
small colors are exactly the three rows and three of the ordinary
names on both grounds, the three row colors agree across the adjacency.

For $X=B+a$ and $X'=B+b$ in this case, if $b\ne v$ then the row
containing $b$ on $Y$ has no member on the common ground. It is thus
the row containing $a$ on $Y'$. Each other row has a member on the
common ground, so its two cores overlap in at least three points.
If $B$ is fixed and $v$ is common, the candidate last ordinary points
outside $B+v$ carry a complete graph colored by these three shared
row names. An edge $ab$ is colored by the row containing $b$ for
$X=B+a$, equivalently the row containing $a$ for $X'=B+b$.
For a fixed color $F$, the edges of its color are transversal pairs
of the restriction of $F$ off $B$. At a vertex $a$, its neighbors in
that color are exactly its row core's intersection with the candidate
last points. On the remaining candidate points outside this neighborhood
and outside $a$, there is at most one edge of that color. Indeed it
must hit every extension of that core in the restriction off $B+a$.
There are at least two distinct extensions, so any such edge must be
the pair of their tips.

## At most five last points for a fixed triple

There cannot be six vertices in the complete graph just described.
Each color degree is at most four, since neighbors in a color lie in
its four-core. Call a color active if it has at least two edges. An
active color has minimum degree at least one by the condition off the
closed neighborhood. It cannot have degree one at a vertex $a$ with
neighbor $b$. On the other four vertices there is at most one edge.
If there were none, all four vertices would have to join $b$, contrary
to the degree bound at $b$. If there is one edge, both vertices off it
join $b$. At least one endpoint of the edge does not join $b$, again
by the degree bound. This endpoint has degree one, and the three edges
at $b$ outside its closed neighborhood contradict the condition.

Thus each active color has minimum degree two. There cannot be three
active colors since the sum of the degrees at any vertex is five. There
cannot be only one active color, since its bound of twelve edges plus
two singleton edges falls short of fifteen. There are two active colors
and zero or one edge of the remaining color. If present, relabel that
edge to $01$. The [same checker](eleven_large_assignments.py) tries every
partition of the remaining edges into the two colors. It finds none
satisfying the minimum degree two, maximum degree four and the condition
off closed neighborhoods. Consequently, in the situation of the edge
transport above, at most five choices for the last point are possible.
The transport and bound also hold when the marked parts of adjacent
sets differ, provided $d$ and $v$ are fixed, because the two swapped
points then differ from $d$ and the same omission argument applies.

## Four choices when one debt is unpaid

Suppose $j=6,r=2$. Fix a triple $B$ and a common $v$ for a set
of nonexceptional bad four-sets $X=B+a$. Either their marked parts
agree or the point $d$ is common. Then there are **at most four** such
choices. To prove this, suppose there are five endpoints, with set $S$.
The common $v$ carries one surplus assignment. The other surplus center
and the unique unpaid mark belong to every $X$ and hence to $B$. The
large colors assigned in $B$ therefore number exactly $e(B)$ and are
absent for every $X$. Every member of one of these colors off $B$ must
contain all five endpoints, so it can only be $S$. The $1+e_v$ large
singleton colors at $v$ have the same property for their exceptions
missing $v$ off $B$, since those exceptions must hit every $X$.

By the adjacency result the three row colors are the same for all five
choices. Consider their colored graph on $S$. A color with at least two
edges is active. If there are at least two active colors, each has
minimum degree at least one and maximum degree at most three. An active
color cannot have a degree-one vertex $a$ with neighbor $b$. The three
vertices off $a,b$ have at most one edge. With none, $b$ would have
degree four. With one edge $cd$, the remaining vertex must join $b$.
At least one of $c,d$ does not join $b$. Its degree is then one and the
two edges at $b$ off its closed neighborhood are forbidden. Thus every
active color has minimum degree two. There are exactly two active
colors, both pentagons, and no edge of the third color.

For a pentagon color, the row core at $a$ consists of its two neighbors
in the pentagon and a private pair outside $S$. Each extension must hit
the edge joining the two nonneighbors. Thus the two possible tips are
precisely those two vertices, and both occur because the core has size
four. At nonadjacent endpoints the common restriction contains the site
using the complement of that nonadjacent pair. The private pairs in the
two cores must consequently agree. Nonadjacency is connected, so the
private pair is fixed. Off $B$ the only members are the five sites made
of that pair and a three-vertex cover of the pentagon, and possibly $S$.
Each pentagon color therefore has at most six members off $B$.

For a color with no edge on $S$, its row cores avoid $S$. At one endpoint
take two distinct extensions of its core. Both avoid at least three
endpoints, and the cores at all those endpoints must lie in their
intersection, hence are equal. Every endpoint's core therefore agrees
with at least three of the five cores. They all agree, since two
disjoint blocks of size three cannot fit. The family off $B$ consists
of extensions of this common four-set and possibly $S$, giving at most
ten members.

There are two possibilities left for the three colors.

* If two are pentagons, the three row families off $B$ have sizes at
  most $6,6,10$. Delete $v$ and its $1+e_v$ assigned colors. Drop also
  the three row colors and the $e(B)$ universal absent colors. The
  resulting twelve-point palette is a one-name saving with at most
  $6+6+10+e(B)+1+e_v\le27$ missing payments, contradicting
  [the 44-loss theorem](Matching-44.md#theorem).
* Otherwise one color is active. It is the complete graph on $S$ minus
  at most two singleton edges of the other colors. Every member off $B$
  in the active family contains at least four points of $S$ or contains
  the complementary triple of one of those missing edges. Prescribe
  two disjoint matching edges on $S$ hitting both complementary triples.
  This is possible by sharing an edge when the triples meet twice, and
  otherwise using the two opposite pairs. These edges also hit every
  four-set of $S$.

  An inactive color without an edge is covered by its fixed four-core
  and possibly $S$. If its only edge is $uw$, the three unaffected
  endpoint cores avoid $S$. The two tips of any such core must be $u,w$
  since $uw$ is transversal. Hence all three cores equal a four-set
  $R$. Any member off $B$ other than $R+u,R+w$ must contain the three
  unaffected endpoints. If it contains only one of $u,w$, it misses the
  other, whose core consists of that included endpoint and three points
  of $R$. This is impossible since the member already has four points
  of $S$. Thus the only further possibility is $S$. The two inactive
  four-cores share at most one point, by choosing an endpoint outside
  both singleton edges. Hit them by disjoint pairs off $S$. All these
  prescribed points avoid $v$. On deleting $v$ and the same colors as
  above, the resulting twelve-point matching hits all possible losses,
  again a contradiction.

## Combining spectral and joint projection charges

For each surviving [exact large placement](Distinct-Leaf-Centers.md#the-joint-bill),
use the same deletion count $d_F$ for a small class on every projected
ground. The [spectral caps](Exterior-Spectrum.md#recursive-size-bounds)
and its original-ground refinements are nonincreasing in $d_F$.
At each order the joint bill has already charged a list of small size
caps, including the limited number of failures at the eligibility
threshold. Match its smallest caps to the smallest spectral size caps.
This maximizes the possible total of their minima: for $a\le b$ and
$c\le d$, swapping gives
$\min(a,c)+\min(b,d)\ge\min(a,d)+\min(b,c)$.
Subtract the remaining charge at each order from the minimum joint room
among deletions of that size. A large class contributes at most one
deletion and contributes zero if it has at most two original exceptions,
since every four-extension record then contains its maximum-degree
center. Thus allow at most one per large longer list, with no duplicate
surcharge for the list already recorded in the original bill.

The [joint-spectrum routine](eleven_large_assignments.py) compares all
nonincreasing sequences of the small deletion counts against those
budgets. For $(j,r)=(6,2)$ it gives respectively 85 and 81 total deletions
with zero or one ordinary excess center. The numbers of mutually
undominated joint bills are 12 and 19. Thus at least 41 or 45 bad
four-sets are required in these two cases. Run
`python3 -B eleven_large_assignments.py --spectrum` to replay these bounds.

There are at most 35 nonexceptional bad four-sets for which $v$
is the ordinary excess center. For $e(X)=2$ the pairs of additional ordinary points
form a graph on ten vertices with maximum degree four by the fixed
triple result, so there are at most twenty pairs. With $e(X)=3$ there
are three possible marked parts, each with at most four last points.
With $e(X)=4$ there are at most three marked parts. Even adding six
exceptional sets gives only 41. Thus at $j=6$, a joint exclusion of the
two marked singleton classes at $v$ would close the remaining case.

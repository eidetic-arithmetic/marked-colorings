# Comparing exceptional pairs at nine block points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [five-point complement setting](five-outside.md#result).
Write $d=|D|=m-5$, $p=d-4$, and let $C$ be the $p$ names seen on
$D$. Each $m-4$ points see at most $p$ names.
Call an outside pair $P$ **robust** if the family $G_P$ of triples
of $D$ extending it to a name outside $C$ is nonempty with empty
intersection. At such a pair assign to each $i\in D$ a name in $C$
missing on $(D-i)\cup P$. On $D\cup P$ each assigned name requires
all the points of its block.

Suppose a robust pair $P=ab$ admits an assignment in which the
two repeated names have blocks totaling **nine points**. Write
$A,B$ for these blocks, of sizes four and five respectively,
$V=A\cup B$, $W=D\setminus V$. Consider a neighboring pair
$Q=ac$ with $G_Q$ nonempty and $|\bigcap G_Q|\le1$.

Then **$Q$ is robust and the same two names repeat**. Each of
$P,Q$ has a single exceptional name, and the two names agree.
The [next argument](nine-blocks.md#theorem) will exclude nine
block points altogether.

## One exceptional name

At any robust pair take an assignment minimizing the total number of
points in repeated blocks. By the [cube theorem](active-cube.md#result)
there are two such blocks, both of size at least four. At all but at most
one point of these blocks the indicated missing name is unique. Indeed changing
it to a different missing name would either reduce the total, by
using a free name, or give a third repeated name by using a singleton
name. The only other possibility is to move the point to the other
repeated block. That would put it in the intersection of all sets
of that name on $D$.

For clarity, this last possibility costs at most **one** point.
A block of size five already fills its occurrence on $D$, and the
only smaller block has size four. Thus at least eight points have
a unique missing name. Any two exceptional triples avoid a common
one of these points. On the corresponding $m-4$ points the other
$p-1$ names in $C$ occur, leaving room for just one more. This
proves uniqueness of the exceptional name at the pair.

## A single exempt point

If $\bigcap G_Q=\{i\}$, leave $i$ unassigned and make the same
assignment at $Q$ for every other point. Call $i$ exempt. If $Q$ is
robust there is no exempt point. Use any such assignment at $Q$.

With an exempt point there are again at most two repeated names.
Prescribe $Q$ and one edge per repeated block on $D\cup Q$, as
in the [original count](five-outside.md#two-repeated-names-at-a-pair).
There must be at least one repeat. With one repeat the block
has size five and there is one free name. A block of four would
leave no free name for three of its points with $i,a$.

With two repeats, count the exempt point together with the repeated
blocks as a set $V'$ of size $s'$. There are $s'-6$ free names.
Size six is impossible by taking four points of $V'$ omitting one
in each block, then adding $a$. The [cube proof](active-cube.md#applying-the-obstruction)
applies unchanged at sizes seven and eight. It only needs two
disjoint blocks of size at least two, the indicated free count and
a singleton name at every remaining inside point. Therefore both
blocks have size at least three. Without an exemption both have
size at least four.

Every repeated name at $Q$ was repeated or free at $P$. A singleton
at $P$ has [only its own common point](five-outside.md#two-repeated-names-at-a-pair)
on $D+a$. The repeated lists, if both of size two, cannot be
disjoint. Four names would disappear on $D+a$ by prescribing a pair
in each of the four blocks. These can be chosen in a linear forest
by the [cycle lemma](five.md#a-general-cycle-lemma), since each block
has size at least three. Schrijver requires $p-3$ names there.

If the lists agree, $Q$ cannot have an exempt point. Otherwise
prescribe the path $i,a,b,c$ on $D\cup\{a,b,c\}$. A stable set
using two outside points can use only $ac$, with no exception because
it avoids $i$. In each pair of corresponding blocks choose a common
edge. Indeed their union fits in a five-set of that name on $D$,
so their intersection has at least $4+3-5=2$ points and excludes
$i$. Both names disappear while Schrijver requires $p-1$.

## A matching on the common ground

Suppose that $Q$ has a repeated name $\tau$ which did not repeat
at $P$. It was free there. Write $G$ for its block at $Q$.
Let $Y=D+a$ and $L_0$ be the names in $C$ other than the two
repeats at $P$ and $\tau$. Thus $|L_0|=p-3$.

We pair the ten points $V+a$. Pair $a$ with the exempt point if
one exists in $V$. Require a pair in each of $A,B$, and one in
$G\cap V$ if $G$ contains at most one point of $W$. We impose
the following refinements.

* With a second repeat at $Q$, it is common to $P,Q$. First
  choose its edge in the intersection of the two blocks as above.
  If needed choose the edge in $G\cap V$, which has at least two
  points in that case and is disjoint from the common edge and
  the exemption. The remaining block of $P$ either has an edge
  already or has lost at most two points, so its edge fits.
* With just the repeat $\tau$ at $Q$, its free name has no common
  point on $D+a$. Indeed every four points in $G+i$ with $a$
  must have that name. Thus the two repeats at $P$ are singleton
  names at $Q$, at points $w_A,w_B$. Require them not to be paired
  together if both in $V$. Choose the edge of $G$ if needed, then
  the edges in $A,B$ if still needed. The first edge avoids both
  singleton points. Also $w_B\in B$, since $B$ itself has that
  name. If $B$ still needs an edge it has at least three points
  available, and we can use $w_B$ and a point different from $w_A$.
  If $B$ was covered already there are at least four unpaired
  points before completing the matching, so we can avoid the
  unwanted pair.

Each full transversal now has one of the **two** remaining free
names at $P$. Use these as signs on a five-dimensional cube.
They are opposite at antipodes. For each split edge $e$ denote its
four common choices by $T_e$. Then
$$
                  Y\setminus T_e\text{ sees all of }L_0.
$$
Indeed the two ends of $-e$ give the two free names. Each
$T_{-e}+w$, $w\in W$, has its singleton name by comparison with
the two ends of $e$. The name $\tau$ is suppressed even on these
sets by the edge inside $G$ or the two required points of $W$.

If $\tau$ is the only repeat at $Q$, then $T_e+c$ must use one
of the two repeats of $P$. It avoids $L_0$, cannot contain $G$
and cannot be exceptional, since it cannot contain both $a$ and
the exempt point. So every split edge must specify at least one
of $w_A,w_B$. The opposite edge must do so too. This forces both
points into $V$, in different pairs by construction. No edge
in either of their directions can be split, since it and its
opposite have only one of those two pairs available. The sign
is independent of both directions. A split edge exists and we
can change those two choices to avoid both points, a contradiction.

## A square with four outside points

It remains to exclude two repeated lists sharing just one name.
Call it $k$, and denote the other repeat at $P$ by $y$ and the
other repeat $\tau$ at $Q$ by $x$. Name the four points outside
$Y$ in order $b,c,u,v$. For each split edge with four-set $T$
make a row of four entries, the names on
$$
                         T+b,\ T+c,\ T+u,\ T+v .
$$
They avoid $L_0$. The first entry is $x$ or the exceptional name
at $P$, since the two repeats of $P$ are suppressed. Likewise
the second is $y$ or the exceptional name at $Q$. If $Q$ has an
exemption, the matching excludes this last alternative. We call
a row **ordinary** when $a\notin T$. In such a row the first two
entries are $x,y$ and the others belong to $\{x,y,k\}$.

On opposite edges entries in different columns must differ.
Consequently opposite rows cannot both be ordinary. The last two
entries of each would have to be $k$, contradicting disjointness.
So there is no split along the pair containing $a$, say $az$.
The sign is independent of this coordinate. Take any split edge
and vary this choice and pass to opposites to get four split edges
with common choices
$$
                  R+z,\ R+a,\ R'+z,\ R'+a
$$
where $R,R'$ are disjoint triples. Write the two rows with $R$
as the ordinary and the other row on that side, and likewise for
$R'$. Each ordinary row is opposite the other row on the other side.

The following two bounds count names outside $L_0$. All the
indicated grounds see $L_0$ by the split-edge property.

* For any one row, its entries in any two columns and the name
  on $R$ with those two outside points (on the $R$ side) use at
  most two names. Delete the four choices of the opposite edge
  from $Y$ and add those two points. The resulting $m-6$ points
  see at most $p-1$ names by the [six-point theorem](six-outside.md#theorem).
* Across both rows on one side any three columns, including sites
  on $R$ with two of these outside points, use at most three names.
  Delete $R'$ from $Y$ and add the three points, giving $m-4$
  points. The same bound applies to all four entries of one row
  by deleting the opposite four choices and adding all four points.

On either side the last two entries of the other row avoid $x,y$
by comparison with the opposite ordinary row. If a last entry of
the ordinary row were $k$, use its column and the first two columns.
The three-name bound forces the other row to start with $x,y$
and to have $k$ in that column. Its remaining entry is then
also $k$. The opposite ordinary row would have no option in either
last column.

Thus the ordinary row ends in two entries from $x,y$. They must
coincide. Otherwise the two-column bound forces $R+u+v$ to use
$x$ or $y$, both forbidden by the opposite side's ordinary row.
Here and below a site on $R$ with two outside points avoids $L_0$
because $Y\setminus R$ sees $L_0$.

Exchange the first two columns and their names if necessary so
the ordinary row on the $R$ side ends in $x,x$. If the ordinary
row on the $R'$ side ends in $y,y$, the two-column bound forces
$R+c+u$ to use $y$ or $x$, both forbidden by $R'+z+v$ and
$R'+z+b$. Hence both ordinary rows end in $x,x$.

The other rows must then both start with the same exceptional
name $E$, since $x$ is forbidden there by the opposite ordinary
row. If the exemption precludes such an entry we already have a
contradiction. The bound on the first two columns together with either last
column forces both other rows to end in $E,E$. Now $R+u+v$
has a name outside $L_0$ different from $x,y,E$, by comparison
with $R'+z+b,R'+z+c,R'+a+b$. This contradicts the three-name
bound on columns $c,u,v$ on the $R$ side.

## Agreement of the exceptional names

There is one remaining one-repeat case. Its block of size five has
a name in common with a repeat of $P$. As above, the free name at
$Q$ cannot repeat at $P$. So the other repeat at $P$ is a singleton
at $Q$, say at $w$. Use the path $i,a,b,c,w$ on $D\cup\{a,b,c\}$.
The common name is suppressed by an edge in its $P$ block, contained
in its five-point block at $Q$. The other name is suppressed on
$D\cup P$ by its block edge and on sets using $c$ by the edge $cw$.
Choose the ordinary edges avoiding $i,w$, possible with blocks of
size at least four. As before there are no stable exceptions, a
contradiction.

We have proved that $Q$ is robust and the repeated lists agree.
For either pair one can find an exceptional triple **avoiding any
two specified points** of $D$. For $P$ prescribe the path
$j,a,c,b,j'$ with those two points at its ends. Suppress each
common name by an edge in the intersection of the corresponding
blocks. These intersections have at least three points, so the
edges fit by the [linear forest lemma](five.md#a-general-cycle-lemma).
Schrijver requires $p-1$ names on $D\cup\{a,b,c\}$. The only
possible stable exceptions use $P$ and avoid $j,j'$. Interchange
the roles for $Q$.

Take a pair $K\subset A$ for which $D\cup P$ minus $K$ sees
all of $L=C\setminus\{\text{the two repeats}\}$. This is possible
by [activity at nine block points](active-paths.md#deleting-a-free-name-at-nine-block-points).
The same ground sees the name on $B$ and the exceptional name at
$P$. Adding $c$ gives $m-4$ points which also see the exceptional
name at $Q$, by avoidance of $K$. Since only $p$ names fit,
the two exceptional names coincide.

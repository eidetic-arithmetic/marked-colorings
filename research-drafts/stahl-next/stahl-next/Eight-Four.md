# The eight-by-four split

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp 105 on two layers

Partition twelve points into $U,T$ of sizes eight and four.
Take three intersecting families of five-sets, called red, blue
and green. Use ordinary demand without marks. Call a site
**outer** if it has four points of $U$ and **middle** if it has
three. There are 280 outer sites and 336 middle sites.

**If green misses the entire middle layer, at least 105 of these
616 sites are uncovered.** In particular this holds if every
green site has at least four points in $U$, as is necessary if
green contains every five-subset of $U$.

The bound is sharp. Take strict majorities on seven of the eight
points, on three of the four and on the remaining singleton of
$T$, using green for the seven. An uncovered site consists of the spare
point of $U$, three of the seven and one of the three, giving
$3\binom73=105$ outer misses.

Consequently an improvement on 90 for three arbitrary families
requires at least **16 occurrences of each color on every
eight-by-four middle layer**. Erase the color on that layer
to apply the bound. This test also holds after keeping just
one label on each covered site.

## Three splits and 35 cuts

Keep a single label per covered site, writing a blank at every
miss. Split $T$ into two pairs $I,J$. At each triple $P$ of $U$
look at $P+I,P+J$. For this split let

* $D$ be the triples showing two different labels,
* $R,B$ those showing red twice or blue twice, respectively,
* $Z$ those with at least one blank, and $Z_2$ those with two.

Write $d,h,z,u$ for the sizes of $D,R\cup B,Z,Z_2$ and
$L=z+u$ for the blank count. The three splits partition the
middle sites.

A **cut** is an unordered complementary pair $A,A'$ of four-sets
in $U$. For a split, inspect the eight entries in $A$, namely
the two entries just defined for each of its four triples.
Also inspect $A'$ in the same way. Count cuts as follows.

| Count | Condition at some side of the cut |
|---|---|
| $b$ | no triple of $D$ |
| $e$ | all four entries at $I$ blank, or all four at $J$ blank |
| $v$ | all eight entries blank |
| $m$ | at most one label among the eight entries |

Call a split bad at a cut counted by $b$, and good otherwise.
The other three counts all concern bad splits. Index all these
numbers and $L$ by the three splits $i=1,2,3$ when necessary.

### The outer sites at a cut

Let $q(A)$ count the points $t\in T$ at which some red or blue
label is possible at $A'+t$ given the middle entries in $A$.
If a label occurs at $I$ in $A$, it is possible at $A'+t$
only for $t\in I$, and similarly for $J$. In a good split, red and blue
are thus confined to opposite halves, possibly with further
restrictions.

Write $w$ for the positive part of three minus the number of
outer blanks at the cut. With $q=\max(q(A),q(A'))$ we have
$w\le(q-1)_+$ with one possible exception. Indeed if green
is used on just one side or neither, the other side has at
least $4-q$ blanks. If green occurs on both, it must be at
the same unique index on each side. This gives at least
$2(3-q)$ blanks, sufficient unless $q=3$ and there are no
blanks. Then the three other indices on each side must have
one label, opposite across the cut. Any label possible at
three indices is possible at all four, since any middle
restriction confines it to two. Hence $q=4$, excluding
the purported exception.

Thus $w\le(q-1)_+$ in every case. Identify the four points
of $T$ with their three bits of split membership. Any two
differ in exactly two bits.

* With no bad split $q\le1$, since opposite bit strings do
  not both occur.
* With one bad split $q\le2$. To use two indices there must
  be one of each label, on the same half of the bad split.
  The opposite half must be blank at the four triples, giving
  a cut counted by $e$ there.
* With two bad splits $w\le1$ unless three or four indices are
  possible on one side. A label possible twice uses two indices
  differing at both bad splits, so is absent from their middle
  entries on the inspected side. To use a third index the other
  label needs one half blank at each bad split. Thus both bad
  splits count this cut in $m$ and $e$. To use four indices both
  labels must occur twice, requiring the cut in $v$ at both.
* With three bad splits $w\le3$. Equality requires all three
  to count the cut in $m$, or at least two in $v$. Indeed if a
  label is possible at three indices it is absent from all
  inspected entries. Otherwise to reach four indices there are
  two choices per label, forming complementary pairs of indices.
  The two pairs differ at the same two splits, so both these
  splits must be entirely blank on the inspected side.

In particular let $r$ count cuts in $v$ at least twice. Then
$$
 r\le\min\left(\left\lfloor\tfrac12\sum v_i\right\rfloor,
                 \sum v_i-\max v_i\right).
$$
Summing $w$ over the cuts gives a number $W$ satisfying both
$$
\begin{aligned}
 W&\le r+\tfrac12\sum_i (b_i+\min(b_i,e_i+\min_j b_j)),\\
 W&\le r+\sum_i b_i-
      \tfrac13\sum_i (b_i+\max_{j\ne i} b_j-35-m_i)_+ .
\end{aligned}
$$
For the first bound give each bad split half a unit, and
another half when counted in $e$ or when all three are bad.
For the second give each bad split one unit but take back a
third if another split is bad and the cut is absent from its
own $m$. In each case $r$ allows one more unit on the stated
exceptional cuts. Both right sides are nondecreasing in every
count. We need $W\le\sum_i L_i$, since the outer cuts have at
least $105-W$ blanks in all.

## Bounding the counts for one split

Let $K(n)$ be the Kruskal–Katona upper bound on four-sets
supported by $n$ triples. In the binomial expansion of $n$ at
rank three, increase the lower indices by one. Then
$$
 b\le\min\big(35,K(z+h),(5(z+h)+4K(z))/8\big),\quad
 e\le K(z),\quad v\le K(u).
$$
For the last term bounding $b$, at most $5(z+h)/4$ four-sets
avoid $D$ by counting triples. If such a four-set contains any
triple of $R\cup B$, its complement also avoids $D$ by
disjointness. Thus at most $K(z)$ cuts counted in $b$ can have
only one side avoiding $D$.

Write $p\le q$ for the sizes of $R,B$ in increasing order.
Both families are intersecting, and neither has any disjoint
pair with $D$. Let $N$ denote the disjointness neighborhood.
We also have
$$
                L\ge |N(R)\setminus B|+|N(B)\setminus R|.
$$
Indeed a neighbor of $R$ cannot have red at either position,
so outside $B$ must have a blank. Where both bounds apply
there must be two blanks.

The [checker](eight_four.py) finds a lower bound for this sum
for every $p,q$ by opposite shifts, just as in
[the matching inequality](Shared-Pair.md#shift-first-and-complete-only-for-matching).
Move $R$ left and $B$ right. The first neighborhood is contained
afterwards in the right shift of the original neighborhood and
the second in the corresponding left shift. Thus neither
difference increases. The two families remain disjoint as lists.
Of the [2431 ideals](weighted_outer.py) of triples, 134 are
intersecting. Use all disjoint pairs of these lists in opposite
orders. In particular $L\le24$ implies $h\le6$.

### Disjoint pairs force good cuts

Let $a$ count unordered disjoint pairs in $D$. Adding the larger
of $R,B$ to $D$ leaves $a$ unchanged. A lower bound for $a$ at
the resulting size $d+q$ comes from the same 2431 ideals. Indeed
ordinary shifts cannot increase the number of disjoint pairs.
Each newly disjoint pair involving a moved set must have its
other set using the vacated point and retained with its mate.
Before the shift use the original moved set with this mate.
These old disjoint pairs were destroyed and are distinct.

Moreover $a\le\binom{35-b}2$. A disjoint pair of triples gives
two good cuts by distributing the two remaining points between
them in either order. The two cuts recover the triples as their
two intersections of size three.

Use two further consequences of Hilton–Milner. If $z\le34$,
$d\ge7$ and $d+p\ge17$, then $a\ge1$. Otherwise $D\cup R$
and $D\cup B$ are intersecting families of at least 17 triples,
so each has a center. Different centers would confine $D$ to
six triples, while a common center would admit at most 21 triples
in their union of size $56-z$. If $z\le33$, $d\ge8$ and
$d+p\ge18$, the same argument after deleting one triple gives
$a\ge2$.

### The case of 34 blanks and 35 bad cuts

In this case $D$ is intersecting. The numerical bounds so far
force $u=0$ and $p>0$, checked in `rows`. Now every member of
$R$ is disjoint from every member of $B$, since two meeting
triples have a common disjoint triple, which would require
two blanks. If both supports have size at least four, each
has size four. Thus $p,q\le4$, $d\ge14$ and $d+p\ge18$,
contrary to the first Hilton–Milner test.

So one family, say $B$, consists of a single triple. Then
$D\cup R$ is a full star of 21 triples. Its center lies outside
that triple, since $R$ is nonempty. The members avoiding that
triple are exactly $R$, giving six. Now $N(B)$ consists of
the ten triples outside $B$'s three points. The 31 triples
in $N(R)$ are those avoiding the center except for the four
triples entirely on the other four points outside $B$'s support.
These two neighborhoods partition the triples outside $D$,
so their nonblank entries are forced blue on $N(R)$ and red
on $N(B)$. Hence $m\le K(31)+K(10)=30$.

## The finite check

Run `leancap-run python3 -B eight_four.py`. The checker uses
the standard library and the existing ideal generator.
For $0\le L\le53$, use every allowed $p,q$ and every $z$
between $\lceil L/2\rceil$ and $\min(L,56-h)$. Apply the
bounds above to get upper bounds on $(b,e,v,m)$, taking
$e,v,m\le b$. At fixed $L$ discard rows dominated in all four
counts. Replace $L\ge54$ by 54 with all four bounds 35.

There are 271 rows. Among their 1,829,960 unordered triples
with repetition and total $L$ below 105, the two bounds on
$W$ give $W\le\sum_i L_i$ except for 13 triples. In each of
these the first split has $20\le L_1\le24$ and $v_1=0$.
The other two have $40\le L_i\le42$. Even the simpler bound
$W\le\sum b_i+r$ suffices if $r\le11$.

## Two splits with at least twelve common vacant cuts

Suppose now $r\ge12$. In either of the last two splits,
at least twelve four-sets
have all four triples in $Z_2$, where $u\le21$. Any twelve
such four-sets use exactly six points. If they used at least
seven, a least positive degree $j$ would be at most six.
Removing that point and counting the two parts of the shadow
by Kruskal–Katona gives at least 22 triples for each
$j=1,\ldots,6$, checked at the end of the script. Thus the
twelve use six points and require at least 19 of their triples.

Choose the same twelve cuts counted by $r$ for both splits.
The remaining two points $a,b$ must be the same for both,
since the cuts keep them together. Two distinct pairs are
kept together in only five cuts if they meet, seven otherwise.
Put $V=U\setminus\{a,b\}$. In each split at most four blanks
remain outside the triples of $V$.

Inspect the triples $a+P,b+Q$ for pairs $P,Q$ in $V$. Between
the positions $(a+P)+I$ and $(b+Q)+J$ impose inequality of
labels when $P,Q$ are disjoint. This bipartite graph stays
connected after at most four vertex deletions. On the side
opposite at most two deletions, any two surviving pairs
sharing a point have a common neighbor since they had three.
The pairs on this side are connected by such steps because
removing four edges from the complete graph on six points
leaves it connected. Every remaining vertex on the other
side still has a neighbor. The same holds with $I,J$ exchanged.

Thus in this split the two positions at $a+P$ have fixed labels
whenever present, and those at $b+Q$ the opposite labels.
At a side $a+S$ or $b+S$ with $S$ a triple of $V$, at least
one of its three pairs has both positions present, with at
most one exceptional side among all twenty cuts separating
$a,b$. Indeed to spoil two sides takes at least five blanks,
since the two lists of three pairs overlap in at most one
position of the list of triples. If the two fixed labels at
$a+P$ differ, this split is good at 19 or more cuts, so
$W\le16+35+35+15<\sum_i L_i$.

Thus in split 2 each center gives a repeated color, red for
one center and blue for the other. On at least 39 of the
40 sides separating $a,b$ both positions of this color occur
somewhere on the side. This excludes the color entirely from
the opposite outer sites.

On a separating cut to have $w>1$ we need a side permitting
at least three indices. Apart from that one exceptional side
the same label must serve all three. Therefore this label
is absent from the first split (the one with $L_1\le24$)
on all four triples of the side. Let $k$ count the cuts with
such a witness and choose one witnessing side per cut.
The required absent labels are opposite for the two centers.
A triple $S$ of $V$ can occur in both chosen sides $a+S,b+S$
only if both positions there are blank in the first split.
So we need at least $k-u_1$ distinct triples outside $D_1$
in $V$. The triples containing a center and a pair of $S$
must also be outside $D_1$. Renaming $a,b$ as a single point
could identify pairs, so instead take two disjoint copies of
$V$, one per center, and use the lower shadow of the $k$
triples in this union. With $K_{3,2}$ denoting the
Kruskal–Katona lower shadow bound, we get
$$
       k+K_{3,2}(k)\le z_1+h_1+u_1=L_1+h_1\le30.
$$
Hence $k\le16$. Allowing the exceptional side gives
$W\le15\cdot3+20+2\cdot17=99$, below the required 100
for these triples. This finishes the proof.

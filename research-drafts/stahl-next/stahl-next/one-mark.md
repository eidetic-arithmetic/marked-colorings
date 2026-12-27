# One marked point at every order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For every $n\ge10$, every point $x$ and integer $w\ge0$, the price
on five-sets for demand $1+w\mathbf1_{x\in S}$ is exactly
$$
                            n-8+w.
$$
Equivalently in every disjointness coloring of the five-sets on
$m\ge9$ points, **some $m-4$ points see at least $m-8$ names**.
This is sharp and places no restriction on the total number of names.

For the equivalence, choose one name per ordinary five-set in a
cover. The complementary marked demands leave only the remaining
names visible on each $m-4$ ordinary points. Conversely, if the
bound failed with $b$ names, use every available name through $x$.
This gives a saving at $w=b-(m-8)$, which is nonnegative by Kneser
(for $m=9$ use the one-name bound). Ordinary coloring and $w$
stars attain the price.

## Reduction to the last two blocks

The cases $n=10,11$ follow from a complementary pair and the
incidence count, respectively. At eleven each name covers at
most 210 five-sets and $462+210w$ incidences are required.
For twelve use [winding](winding.md#marked-consequence), for
thirteen the [incident-square proof](square-cube.md#the-price-with-one-marked-point).
Take a least failure of the local assertion, with $m=n-1$ ordinary
points and $p=m-9$.

By deleting a point, some $d=m-5$ points $D$ see $p=d-4$ names
$C$. Let $H$ be the five remaining points. No site with just one
outside point can have a name outside $C$. For each outside pair
$P$, let $G_P$ consist of triples in $D$ with a name outside $C$
when extended by $P$. The [five-point theorem](five-outside.md#result)
gives a robust pair $P=ab$, meaning $G_P$ is nonempty with empty
intersection. At each $i\in D$ assign a name missing from
$(D-i)\cup P$. Its occurrences on $D\cup P$ must contain all
points assigned to it.

Exactly two names repeat. By the [cube of signs](active-cube.md#result)
and [nine-point exclusion](nine-blocks.md#theorem), both of their
blocks $A,B$ have size five. Put $V=A\cup B$, $W=D\setminus V$,
$F=V\cup P$. Every point $w\in W$ has a singleton name.
There are four free names. Write $L$ for these four together
with all singleton names, so $|L|=p-2$. A five-set of $F$ that
contains neither block nor $P$ is called admissible. It must
receive a free name.

We give the remaining argument. Its small path enumeration is
[block_paths.py](block_paths.py) and uses only the standard library.

## Edges and paths on one block

Work on either five-point block $X$, writing $Z$ for the other one.
Call an edge of $X$ bad if some free name is absent from the admissible
five-sets avoiding the edge. Label the edge by one such name. Thus a
site with that name must meet that edge whenever it is admissible.
There are at most three labels on the block, since four points of $Z$
with $a$ give an admissible set missing the entire block.

Call an order of $X$ suitable if **every subset without consecutive
points misses some good edge**. We will show that on each block
at most one point cannot start a suitable order, and there is
**at most one such point in total** across both blocks.

All the following tests apply also to a subgraph of the labeled
bad edges. Use $0,1,2$ for the available labels on this subgraph
and $3$ for the omitted free name.

### Two elementary tests

* For any one label and any order of $X$, some subset without
  consecutive points meets all its edges. Prescribe the path in
  that order, the edge $P$ and an edge in $Z$. On $F$ all stable
  sites are admissible. All four free names are required by
  Schrijver on twelve points.
* For each $I\subset X$ of size at most four allow all free names
  for which $I$ meets every edge of that label. These are options
  for any site with trace $I$ and exactly one point of $P$. If a
  trace $I'$ has just one option, remove it from every disjoint
  trace $I$ with $|I|+|I'|\ge3$. Indeed each site of type $I$
  has a disjoint partner of type $I'$, since the two sites together
  need at most five points of $Z$ and may take different points of
  $P$. Iterate to stability. An empty list is impossible.

### Deleting two points

Two differently labeled stars cannot have distinct centers
$i,j$ and **two common leaves** $s,t$. Otherwise on $F-i-j$
pair $s,t$, include the pair $P$ and an edge in $Z$, and complete
to a perfect matching. Every full transversal misses the two
star labels, since in the absence of a center both leaves would
be required. The other two free names give opposite signs at
opposite transversals.

For each split edge with choices $T$, the site $T+i$ must use
the first star label. It cannot use the second or either sign,
by the matching and the two ends of the opposite edge. Likewise
$T+j$ uses the second star label. Thus $F\setminus T$ sees all
four free names by using the opposite choices. Each $T+w$ for
$w\in W$ is now forced to have its singleton name. It follows that
$(D\cup P)\setminus T$ sees all of $L$ for every split edge,
contradicting the [cube of signs](active-cube.md#result).

### Deleting three points

Retain just two points $i,j$ of $X$, and write $M=X\setminus\{i,j\}$.
Suppose the only label allowed by the edges at each of the singleton
traces $\{i\},\{j\}$ is 3. Use the initial lists, testing only
which edges are met. Pair $i,j$, the points of $P$, and four points
of $Z$ in two further pairs.

For opposite choices $T,T'$ of four endpoints with $i\in T$, both
$T$ and $T'$ extended by the fifth point of $Z$ have name 3.
Thus the lists of names on $T+x$ and $T'+x$ for $x\in M$ satisfy

* the entries are from $0,1,2$ and meet the corresponding edge
  requirements at $\{i,x\}$ or $\{j,x\}$, and
* equal entries on opposite lists must have the same index $x$.

It is impossible that these two rules force both lists to have
three distinct entries. Otherwise the opposite list together with
its name-3 site shows all free names on $F\setminus T$. All
singletons at $T+w$ are forced as before, and every choice of
four endpoints is active for $L$. This contradicts the four-pair
case of the [cube theorem](active-cube.md#result). If no lists
obey the two rules that is already a contradiction.

### The finite check

Adding bad edges cannot create a suitable order. For each of the
thresholds one and two unavailable starting points it therefore
suffices to test the inclusion-minimal graphs reaching that threshold.
The checker enumerates all $2^{10}$ edge sets, testing every
ordering of the five points and every stable subset in that order.
It checks minimality by all single-edge deletions, then takes the
lexicographically first representative under the 120 permutations.
On each representative it checks all labelings with three labels
by the preceding tests. Run `python3 -B block_paths.py`.

| Unavailable threshold | Edges | Labelings | Survive |
|---:|---|---:|---:|
| 1 | 01 02 03 12 13 | 243 | 36 |
| 2 | 01 02 03 04 12 13 14 | 2187 | 0 |
| 2 | 01 02 03 04 12 13 24 | 2187 | 0 |
| 2 | 01 02 03 12 13 23 | 729 | 0 |

In every surviving labeling all three labels occur and any two
have incident edges of their respective labels. Thus at most one
starting point is unavailable on a block.

Suppose both blocks lose a starting point. Each then has a subgraph
as in the first row. If their label sets agree, four points of
$A$ with $a$ and four of $B$ with $b$ both require the fourth
free name, contradicting disjointness. If the label sets differ,
split all four names into two pairs, one from each label set.
Choose incident edges for the first pair on the first block and
for the second pair on the second block. The four points of $V$
outside their union give an admissible site with $a$ avoiding an
edge of every label. This too is impossible. This proves the
assertion about the starting points.

## Finishing the five-point complement

Call a pair joining $a$ or $b$ to $H\setminus P$ a crossing pair.
By [the neighboring-pair lemma](paired-edges.md#neighboring-pairs-with-two-five-point-blocks),
each crossing pair is weak (its exceptional triples have at least
two common points, including an empty family), or is robust with
the same repeated names as $P$. In the latter case the two blocks
are identical since both names have their unique occurrences on $D$.

For any such robust neighbor $Q$, the
[avoidance proof](adjacent-pairs.md#agreement-of-the-exceptional-names)
works verbatim. Both $G_P,G_Q$ have a triple avoiding any two
specified points. Also the exceptional names at $P,Q$ agree.
Indeed any good edge $K$ of $A$ leaves all four free names on
$F\setminus K$ and all singleton names on $(D\setminus K)\cup P$
by the [singleton test](active-paths.md#a-test-on-at-most-twelve-points).
This ground also sees the name on $B$ and the single exceptional
name at $P$. Adding the third outside point forces agreement.
A good edge exists by taking the empty stable subset in a suitable
order. As in [the disjoint-pair argument](nine-blocks.md#two-disjoint-robust-crossing-pairs-are-impossible),
two robust crossing pairs cannot be disjoint.

If $ac$ is robust and $bc$ weak, prescribe $b,a,c$ consecutively
on $D\cup\{a,b,c\}$ and suitable paths on $A$ and $B$. If
$G_{bc}$ is nonempty, pick a common point which can start its
block path, or lies outside both blocks. At most one point is
unavailable so this is possible. Attach it to $b$ to block every
exception. The prescriptions form a linear forest.

Both repeated names disappear. Indeed on $D\cup P$ and $D\cup ac$
the blocks themselves are forbidden. For a stable site with $bc$,
its trace on $A$ misses some good edge $K$. The $p$ names already
seen on $(D\setminus K)\cup P$ exclude the name of $A$ even with
$c$ added. Similarly its trace on $B$ excludes the name of $B$.
Thus there are at most $p-2$ names where Schrijver requires $p-1$.

Hence for each $c\in H\setminus P$ both crossing pairs through
$c$ are robust or both are weak. At most one $c$ gives robust
pairs, leaving [four weak crossing pairs](nine-blocks.md#the-final-four-crossing-pairs),
which is impossible. This proves the theorem.

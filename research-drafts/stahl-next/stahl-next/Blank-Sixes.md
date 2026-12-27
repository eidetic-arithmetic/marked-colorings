# Assigning colors at blank six-sets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A replacement for local coverage

Take a partial proper three-coloring of five-sets on twelve
points. Suppose the misses are pairwise intersecting. A
six-set $S$ is blank if every five-set in it is missed.
Put
$$
             b(S)=\#\{C\text{ missed}: |C\cap S|=4\}.
$$
We prove the following replacement for the assumption that
every six-set contains a colored site.

**If $b(S)\le7$ for every blank six-set, one can recolor some
colored sites, keeping exactly the same misses, and assign
each blank six-set a color avoided on every disjoint site.**
The recoloring uses only five-sets disjoint from a blank
six-set. If such assignments are already possible, no bound
on $b(S)$ is needed.

Use the resulting colors and assignments to determine the
[active misses and state moves](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps).
Then the same [local mixing test](Transfer-Cuts.md#the-theorem)
holds. Fewer than 90 misses force a connected graph of mixing
colors in every component admitting an odd crossing walk.
In particular the test applies to blanks with few neighboring
misses, and more generally to any assignment of representatives
avoiding disjoint colored sites. We give the details of that
extension below. The count seven is a sufficient bound.

## The list on a complementary site

Fix a blank $S$ and write $H=U\setminus S$. Every miss must
meet $S$ in at least two points since it meets every facet
of $S$. In particular every $H-w$ for $w\in H$ is colored.
The sites disjoint from $H-w$ are the facets of $S$ and the
sites
$$
                       S-\{a,b\}+w,\qquad a,b\in S,\quad a\ne b.
$$
Label the edges $ab$ of the complete graph on $S$ by the
colors of these last sites, leaving missed sites unlabeled.
Call this graph $G_w$. The colors unused in $G_w$ are exactly
the available colors for $H-w$. There is at least one. Say
a color is forced there if it is the only one.

For $a\in S$, let $D_w(a)$ be the colors incident at $a$ in
$G_w$. For distinct $w,v\in H$,
$$
                   |D_w(a)\cup D_v(a)|\le2.                    \tag{1}
$$
Indeed $a+(H\setminus\{w,v\})$ is colored since it meets $S$
only once. It is disjoint from every site supplying either
incident color.

**If all three colors are forced among the six sites $H-w$,
then $b(S)\ge8$.** Choose one graph for each forced color,
writing $G_i$ when it omits color $i$ and uses both others.
At each of the six vertices, enlarge the three incident-color
sets to one of eleven types. If none has size two, take any
one allowed color in each position, retaining the existing
color when present. This gives eight types. If position $i$
has both allowed colors, by (1) the other two positions
can only use their respective intersections with that pair.
This gives the three remaining types.

An edge whose endpoint types have disjoint sets in a position
must be unlabeled in the corresponding graph. Each position
must permit both allowed colors somewhere. Here is the entire
count, using three-bit masks for colors.

~~~python
from itertools import combinations, combinations_with_replacement, product

pairs = [6, 5, 3]
singles = [[x for x in (1, 2, 4) if x & p] for p in pairs]
types = list(product(*singles)) + [tuple(p & q for q in pairs) for p in pairs]
low = 45
for row in combinations_with_replacement(types, 6):
    cost = 0
    for i in range(3):
        edges = [a[i] & b[i] for a, b in combinations(row, 2)]
        if any(not any(m & x for m in edges) for x in singles[i]):
            break
        cost += edges.count(0)
    else:
        low = min(low, cost)
assert low == 8
~~~

Unlabeled edges in these three graphs give distinct misses
counted by $b(S)$, proving the assertion.

## Satisfying the lists simultaneously

Two distinct blanks meet in at least three points. Otherwise
deleting one point in each could give disjoint misses. Their
complementary six-sets therefore also meet in at least three
points, so **all sites subject to recoloring intersect each
other**. The available lists computed above suffice for
properness.

Two blanks can share a site subject to recoloring only when
they meet in five points. Join such blanks. A neighbor
$S-s+w$ of $S$ forces all five edges at $s$ in $G_w$ to be
unlabeled. Two neighbors would force either ten unlabeled
edges in two graphs or at least nine in one. Under $b(S)\le7$
the components are therefore singletons or pairs.

At an isolated blank choose a color not forced anywhere on
the six complementary sites. Each list there allows avoiding
that color. At adjacent blanks $L+s,L+t$ the only shared
site subject to recoloring is $U\setminus(L+s+t)$. Its
available colors omit the colors on the ten sites
$$
                         L-\{a,b\}+s+t,\qquad a,b\in L .
$$
At least eight of these sites are colored since the adjacent
blank already accounts for five of the seven possible misses
in the relevant graphs. If the shared site is forced, keep
its color and handle each blank separately as above.

Otherwise these ten sites have only one color $i$ among
the colored ones. We claim neither blank has any complementary
site forced to $i$. For $S=L+s$ the graph $G_t$ has color $i$
incident at every vertex of $L$, since at most two of its
edges inside $L$ are unlabeled. A different graph $G_w$
omitting $i$ cannot have two colors at any vertex of $L$
by (1). It has at most two unlabeled edges, so every vertex
of $L$ has an incident color. The colors agree throughout
$L$ since the complete graph on five vertices remains
connected after deleting two edges. Every edge of $G_w$
touches $L$, so $G_w$ cannot force $i$. The same holds at
the other blank. Thus both blanks can use representative $i$.
This proves the simultaneous assignment.

## Using the representatives

Suppose the assigned color of each blank six-set avoids all
disjoint colored sites. Give any larger blank set a color
avoiding all disjoint colored sites as well, possible since
there is at most one such site. Two blank sets of size at
least six cannot be disjoint. On a nonblank set use a color
of a contained site.

The [odd walk proof](Monochrome-Swaps.md#an-odd-walk-before-assuming-monochromatic-swaps)
then goes through unchanged, with the following conventions.

* A signed face is regular if one side has a colored site
  or has size at least six. Use the chosen representatives
  as before. Representatives on disjoint sides cannot agree.
  Thus the same dual-cell argument applies. The only
  nonregular faces through dual dimension three are still
  a miss opposite a four-set and their reversals.
* For a miss $C$ take the palette at $C+t$ to consist of
  the assigned color alone if that six-set is blank. The
  palette is nonempty and still avoided by every disjoint
  colored site. At active misses it is forced to be a
  singleton by the rainbow triangle. In particular two
  active misses in the same six-set use the same color
  there, including on a blank. This is the common color
  used when comparing two swaps in the
  [two-group argument](Separated-Support.md#two-groups-of-swaps).

All uses of coverage in the products, transfers and integrated
bits are accounted for by these conventions except for the
last [extra-set comparison](Transfer-Cuts.md#integrating-the-bits).
Here is a shorter argument for it that also permits blanks.
Use the notation there. If $Y=I\cup R\in\mathcal Y_0$ were
an extra set, take $z$ the remaining point of $V$ and choose
$w\in W\setminus R$ with label different from $z$ at $Y$.
At the state with representatives $w,z$ and the sole point
of $P$, take any $a\in R$. Then $Y-a+w$ is a type I miss.
So $a$ cannot cross, since the opposite site of that crossing
would be disjoint from $Y-a+w$. Nor can $a$ swap to $w$,
since a swap stays in type II. The first group cannot receive
this swap either. Thus $Y-a+z$ is a type II member. But
$$
                            Y-a+z+w
$$
is a six-set extending the type I member by $z$ in its
first block $P\cup V$, and the type II member by $w$ in
its second block. These require different colors on the
same six-set, impossible even for a blank.

This proves the local mixing test with representatives.
In particular if an assignment is chosen for which one
color is locally separated in one odd component, the
original number of misses is at least 90.

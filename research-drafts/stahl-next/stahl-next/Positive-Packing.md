# Excluding the four residual products by packing

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Use the [exterior and active swap hypotheses](Triple-Shapes.md#the-reduction)
on a partial proper three-coloring of five-sets on twelve
points, with at most 89 misses. At each active site the
exterior vertices all see two labels, vertices missing
different labels have a labeled pair, and at each deletion
the replacements giving active sites all miss the same
label, if any. Connect active misses by exchanges preserving
their exterior classes.

**None of the four residual components in
[the opposite-site test](Opposite-Swaps.md#result) occurs.**
Consequently only isolated preserving components and a pair
of type $331$ moving in the singleton can have positive charge.
This does not require the missed substitutions to lie
in one class.

We give the accounting and justify the finite checks in
[positive_packing.py](positive_packing.py). Use the
[matching charges](Shared-Columns.md#two-triples-and-a-singleton)
in units of $1/600$, so the required excess is at least 146.
We will get a nonpositive total whenever one of the four
components occurs.

## Which components need a separate charge?

The table gives upper bounds on **total** excess. Use
[bit values](Triple-Shapes.md#small-supports) separately
inside each exterior support. A row specifies all choices
of the three classes, independently. The last column is
the number of distinct mandatory misses, including the
members themselves.

| Name | First | Second | Third | Charge | Misses |
|---|---|---|---|---:|---:|
| A | $13,14$ | $7$ | $1$ | 11444 | 68 |
| B | $15,23$ | $3$ | $1$ | 5348 | 64 |
| C | $15$ | $3,5$ | $1$ | 1748 | 54 |
| D | $15$ | $3,6,12$ | $1$ | 822 | 63 |
| E | $7$ | $7$ | $1$ | 6514 | 46 |
| F | $15$ | $3$ | $1$ | 2674 | 41 |
| G | $7$ | $3$ | $3$ | 12514 | 61 |
| H | $7$ | $7$ | $1,2$ | 3956 | 38 |

The bounds for A and H use
[the additional discount](Triple-Shapes.md#an-extra-use-of-a-reversed-mark)
and [the shared column](Shared-Columns.md#two-triples-and-a-singleton).
For B use 2674 per member, and for C and D use the
[pair factor](Shared-Columns.md#a-four-class-and-a-pair).
The isolated charges use just the same-class erasures.
The [pair graph theorem](Pair-Graph-322.md#the-result)
puts every $322$ in G.

A component saving at least 734 per member **on average**
can pay 734 for any subset of its members. This suffices for
every remaining component with the exceptions listed below.

* Every $511$ saves 3086. At $331$ with at least three
  singleton choices the saving is at least 1766. With
  one or two choices repeat the
  [small support calculation](Triple-Shapes.md#small-supports)
  for charges strictly between $-734$ per member and zero
  inclusive. The same large support exclusions apply,
  since they depend only on the number of misses. The
  checker finds just three further possibilities. In all
  three the second and third columns are $7$ and $1,2$.
  Call them I, J, K with first columns respectively
  $7,11,13,14$ and $14,22,25,26,28$ and $97,98,100,104,112$.
* For $421$ with a moving singleton the
  [true swap savings](Active-Erasure.md#savings-on-a-component)
  give excess at most $2674-3120b-1080l_2$ per member,
  where $b$ counts singleton swaps and $l_2$ pair swaps.
  The count uses only preserving swaps and singleton
  erasures at these swaps. It suffices unless $b=1,l_2=0$.
  In this case the pair factor is fixed. Omit the singleton
  and one point of the four-class. When the other moving
  point is paired into the four-class, both disagreements
  at the two points of the pair share their columns with
  the other incident member. On this event no true swap
  savings were counted at either edge for these disagreements.
  Thus [column sharing](Shared-Columns.md#a-saving-at-a-common-split)
  saves another $4\cdot(3/5)\cdot600=1440$ per member.
* For $421$ with a fixed singleton the pair estimate gives
  excess at most $2674-3600(2t-n)/t$ with $t$ graph edges
  on $n$ vertices. Thus a graph with $t\ge n$ saves at
  least 926. The [four-class reduction](Four-Shapes.md#the-reduction)
  and [opposite-site test](Opposite-Swaps.md#result)
  cover the trees with one or two edges and the three-edge
  path, leaving only the entries of the table in those cases.
  The **three-edge star** has saving $3000-2674=326$ per
  member and must be kept among the exceptions. Include it
  with the trees on four through six edges. For all these
  trees the four-class is fixed. The checker applies the
  four-class count to support size $4+b$ with
  $1\le b\le6-t$, using $t$ edges on $t+1$ vertices.
  Take maxima at repeated profiles. For $t=3$ the lower
  bounds are 95, 115, 103 at $b=1,2,3$ respectively.
  The bound is at least 90 throughout.

In particular any remaining exceptions have nonpositive
charge. We need only know which of their members could
belong to a given family of mandatory misses.

## Mandatory sites and relative positions

For any component use the full list of mandatory sites
in the [opposite extension rule](Opposite-Swaps.md#a-single-bit-for-several-representative-triples).
At a member and a transversal take the opposite four-set
and specify the three colored extensions. On the other
extensions specify the corresponding swap color or a
miss by that rule. Include the members as misses.
Write $M$ for the resulting miss family, $J_0$ for
the members and $Y=M-J_0$.

Fix a root component from A through D. At a tree exception
of size $t$ with fixed four-class $S$, its $t$ members
avoid $S$ and its other mandatory misses all take three
points of $S$. Their total including the members is
$$
               84-3t-4\binom{6-t}2 .
$$
Indeed there are seven points off the four-class and the
singleton. Each pair there that is neither a tree edge
nor wholly outside the tree gives one miss for each
three-subset of $S$. Thus for each $S$ the overlap with
$M$ is bounded by the number of $M$ taking three points
of $S$ plus the lesser of $t$ and the number avoiding $S$.
The checker finds the resulting union size at least 90
except possibly at roots C and D with the very same
four-class $S$, and at root B with $t=3$ and $S$ one of
its two four-classes. In all these cases every site in $Y$
meets $S$, so $Y$ contains no tree member.

For the other partners A through K test all relative
positions by the following procedure.

1. In each of the two shapes group the twelve points by
   the transpositions preserving its three exterior families
   individually. These classes allow all permutations
   internally, since transpositions in a group are closed
   under conjugation by each other.
2. Take one bijection for each matrix of nonnegative integer
   intersection sizes between the two group partitions.
   Indeed any other with that matrix is obtained by
   permutations inside the source groups followed by
   permutations inside the target groups. To generate it,
   assign each source group in turn, splitting its points
   among the remaining target capacities in every possible
   way. Use the next available points in each target group.
3. Require disjoint member lists, at most 89 distinct
   mandatory misses in the union, no mandatory color
   at a mandatory miss, and one of the six permutations
   of the partner colors making all common colors agree
   and excluding equal colors at disjoint sites.

The only surviving position for I through K is one at C,
and there no partner member belongs to $Y$. Consequently
every active site of $Y$ can be charged at the rate 734
unless it belongs to a partner among A through H.

## A lower bound on usable sites

Every inactive site pays at least 734 when ordinary, meaning
that no complement of an extension is tricolored, and at
least zero otherwise. We count sites of $Y$ with no such
tricolored complement. It is enough for this count to use
the mandatory colors at the root alone. We may also have
specified a set $N$ of extra mandatory misses outside $M$.

Consider all six-sets $S$ meeting $Y$ in the sense of
containing one of its sites. If the complement is tricolored,
every five-face of $S$ is missed. Discard $S$ if it has
a mandatory colored face or if there is no choice of three
distinct faces of its complement realizing the three colors,
where each choice must lie outside $M$ and meet every
mandatory site of that color. Write $Y_S$ for the faces in
$Y$ and $Z_S$ for the faces outside $M\cup N$.

For weights $0\le w_y\le1$ on $Y$, give each candidate the
value $v_S=\sum_{y\in Y_S} w_y$. Ignore zero values.
Write $d_z$ for the multiplicity of $z$ among the resulting
$Z_S$. Set
$$
                      c_S=\sum_{z\in Z_S}1/d_z.
$$
Actually realized candidates have total cost at most
$89-|M|-|N|$, since each further miss contributes at most
one. Their total value bounds the weight of the sites
disqualified from the count. Sort by increasing $c_S/v_S$,
use all affordable terms and the affordable fraction of
the next. By fractional knapsack this upper bounds that
total. Subtract from $\sum w_y$ and round up to obtain a
lower bound on the number of usable sites.

The checker takes the best of three choices. First give
all sites weight one. Next drop sites occurring in at least
three candidates with $|Y_S|=3$. Finally keep these zero
weights and reduce to $9/11$ those occurring in exactly
one candidate with $|Y_S|=3$. These choices prevent repeated
charges for one site from using too much of the bound.
Only the inequality $0\le w_y\le1$ is required.

## Simultaneous partners

There are at most three components F. This follows from
the [packing of isolated members](Singleton-Exteriors.md#packing-the-isolated-members)
with one additional case. Two preserving-isolated members
at distance one must have disjoint supports of their two
nonswap classes. Each support therefore has size three,
and their union consists of the six points outside the
two members. The exchange is in the four-class. A common
opposite miss would have to use both exchanged points,
since using a shared point would give the same opposite
four-set and hence the same member. Among its other three
points it must have two in one support and one in the other,
with the roles reversed from the other member. Thus this
overlap is zero. The distinct-four-class estimate still holds,
and the equal-four-class argument uses only the colored
extensions of a common four-set, which are unchanged.
This proves the claimed bound.

First suppose no other A through H occurs. Take $N$ empty.
The usable count times 734 exceeds the root charge in
every case. Otherwise fix a partner among A through H
maximizing its number of mandatory misses outside $M$.
Take its relative position from the list above and set $N$
to these extra misses. The other partners can no longer
be positioned independently up to the root permutations.
Thus expand the list by all permutations within the root
groups, retaining each distinct triple consisting of name,
extra miss set and active member set.

Bound the bill as follows.

* Charge the root by its table entry. For each possible
  partner charge its table entry plus 734 per member in $M$,
  so that none of its members need pay for $Y$.
* Include the chosen partner. Other positions must have at
  most $|N|$ extra misses each and the union of **all**
  extra misses has size at most $89-|M|$. Require disjoint
  member sets and at most three partners F.
* Maximize this bill over all such sublists, without needing
  any further color constraints. The recursive check chooses
  the next remaining entry and continues on entries still
  untried, carrying the union of misses, the occupied members
  and the count of F. Stopping at any step is allowed.

Every actual collection is represented, and no two of its
components have identical member sets. Therefore a nonnegative
margin of the usable count times 734 over this upper bill
proves the contradiction.

## Replay

The columns give root miss count, candidate six-sets, usable
count without a partner, partner positions among A through H
and among I through K, expanded A through H positions, and
minimum margin in the partner check.

| Root | Misses | Candidates | Usable | Partners | I–K | Expanded | Margin |
|---|---:|---:|---:|---:|---:|---:|---:|
| A | 68 | 114 | 32 | 8 | 0 | 60 | 30842 |
| B | 64 | 108 | 23 | 7 | 0 | 72 | 25194 |
| C | 54 | 88 | 4 | 124 | 1 | 7134 | 5096 |
| D | 63 | 84 | 14 | 11 | 0 | 81 | 10240 |

~~~sh
leancap-run python3 -B positive_packing.py
~~~

All margins are positive. The four residual roots A through D
are excluded.

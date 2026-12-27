# One balanced rainbow four-set forces ninety of each color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Take a proper four-coloring of five-sets on twelve points.
Call a four-set $A$ rainbow if its extensions use all four
colors, and balanced if they use each color twice.

**If there is even one balanced four-set, every color is used
at least 90 times.** This applies to any partial proper
three-coloring with pairwise intersecting misses by using
color 4 for those misses. No coverage hypothesis on six-sets
is needed. The result is sharp, for example by the six-point
design and two triples in the
[monochromatic swaps example](Monochrome-Swaps.md#the-theorem).
Indeed take one point of each triple and two points of the
six-set. The four exterior points from the six-set then give
two occurrences each of the remaining two colors.

Use [rainbow transitions](Separated-Four.md#the-test). From
a rainbow four-set, choose one point of each exterior color
and move to the four-set complementary to the starting set
and these four representatives. Each representative retains
its color, by disjointness from the three other witnesses.
If the component of a balanced member consists entirely
of balanced members, the [paired classification](Paired-Rainbows.md#the-sharp-ninety-for-a-balanced-component)
gives the conclusion, applying it with each of the colors
in the role of color 4.

Otherwise somewhere in the component a balanced $A$ has an
unbalanced neighbor. We prove the conclusion just from this
local situation. In particular there is no restriction on
which colors can occur as singletons, extending the
[two-color protection argument](Two-Flexible.md#the-result).

## Four functions on a cube

Use labels $0,1,2,3$, interior points $8,9,10,11$ of $A$,
and exterior pairs $2i,2i+1$ in color $i$. For each four-bit
vector $v$ take the neighbor $B_v$ consisting of points
$2i+v_i$, so its representatives $t_i$ are the other members
of these pairs. For each $x\in A$ write
$$
                     f_x(v)=\text{color of } B_v+x.
$$
There are two restrictions.

1. If $f_x(v)=i$ and $f_x(w)=j\ne i$, then $v,w$ differ
   in coordinate $i$ or $j$. Otherwise their representatives
   $t_i,t_j$ coincide. Returning from $B_v$ with $x$ in place
   of $t_i$ forces $A-x+t_i+t_j$ to have color $j$. The
   corresponding return from $B_w$ forces color $i$.
2. For $x\ne y$ we have $f_x(v)\ne f_y(\bar v)$, since
   $B_v+x$ and $B_{\bar v}+y$ are disjoint.

A neighbor $B_v$ is balanced if and only if its column of
four values $f_x(v)$ is a permutation, since the four
representatives already supply one of each color.

The [checker](balanced_neighborhood.cpp) lists all 2,056
possible single words satisfying rule 1, in lexicographic
order on the values at vectors $0,\ldots,15$ with coordinate
0 in the low bit. Indices start at zero. It forms sorted
quadruples, allowing repeated words subject to rule 2
for distinct positions. This sorts the interior points.
The remaining 384 symmetries permute labels and exterior
pairs together and independently exchange the two points
within each pair. With permutation $p$ and switch mask $m$,
a word $f$ becomes $p(f(w))$ at $v$, with
$w_j=m_j\mathbin{\mathrm{xor}}v_{p(j)}$.

Keep only lexicographically least sorted tuples in each
orbit. It is safe to reject a prefix if some transformed
and resorted prefix is smaller. Resorting after adding the
remaining entries can only further decrease those first
positions. In the code, if the minimum possible image of any
entry is below the first one, the prefix is rejected at once.
Otherwise a smaller tuple must take some entry to the first
one, so only the corresponding minimizing transformations
need to be tried. The counts of prefixes of lengths zero
through four are
$$
                  1,\quad 13,\quad 935,\quad 35799,\quad 1203487 .
$$
Three final quadruples have every column a permutation,
leaving 1,203,484 cases.

## Checking the counts

The initial assignments are the extensions of $A$ by its
exterior pairs, the sites $B_v+t_i$ of color $i$, and the
sites $B_v+x$ prescribed by the quadruple. Duplicate assignments
are counted just once. All other sites have lists of all four
colors initially. Apply these operations.

* Every singleton list forbids its color on all disjoint
  sites. Propagate this until no further change or a list is
  empty.
* On the sites with any one common two-element list use the
  graph of disjointness. An odd cycle is impossible. In each
  connected component each of the two colors must occur
  at least as often as the size of the smaller bipartition
  class. Add these lower bounds to the forced counts.
* If needed, split into the two possibilities at a site
  with a two-element list and repeat. The choice of split
  favors sites involving the color with the weakest count,
  and then those with many disjoint sites sharing their list.
  A branch succeeds only on a contradiction or on proving
  at least 90 uses of every color.

Only seven cases need such splitting when using the next
argument for the two specified quadruples.

## Edge prices in two cases

For four copies of word 3 or four copies of word 7, propagate
the initial assignments and use the
[integer table](balanced_neighborhood.txt). These words are
$0000000033333333$ and $0000020233333333$. Permute the four
interior points freely, and interchange each exterior pair
whose coordinate the word ignores. This group preserves the
assignments. Each orbit $X$ of five-sets is indexed by the
least bit mask of a member, with point zero in the low bit.
The checker verifies a common list $L_X$ on each orbit.

Let $p_X(j)$ be the fraction of sites of color $j$ in $X$.
If orbits $X,Y$ have some disjoint representatives, then
$$
                        p_X(j)+p_Y(j)\le 1
$$
by moving this disjoint pair by a uniform group element.
This works also for $X=Y$. A table line gives word index,
target color $c$, orbits $X,Y$, color $j$ and nonnegative
integer price $w$. For this target, add $w$ to each of the
two fees $b_X(j),b_Y(j)$, starting at zero. By the displayed
inequality the number of sites of color $c$ is at least
$$
       \sum_X \min_{j\in L_X}\bigl(|X|[j=c]+b_X(j)\bigr)
                           -\sum_{\text{lines for }c}w .
$$
Indeed replacing each minimum by the average with probabilities
$p_X(j)$ gives an upper bound on this expression which is
at most the desired count. The table gives bounds
$(94,92,92,94)$ and $(110,112,105,127)$ respectively.

## Replay

Run with assertions enabled in this directory.

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra balanced_neighborhood.cpp -o /tmp/balanced-neighborhood
leancap-run /tmp/balanced-neighborhood
~~~

All tests use integer arithmetic. The table is needed only
for the two indicated cases.

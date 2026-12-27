# Start with the least rainbow profile

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The results

In a proper four-coloring of the five-sets of twelve points,
each of the following conditions implies **at least 90 sites
of each color**.

1. A four-set has extension counts $3,2,2,1$ in some order.
   There is no restriction on the profiles elsewhere.
2. Some nonbipartite rainbow component uses only the profiles
   $4211$ and $5111$, allowing any mixture of the two.

Thus a counterexample needs a $3311$ member in **every**
nonbipartite component. It has no $2222$ or $3221$ anywhere.
The first exclusion follows from the [balanced theorem](Balanced-Neighborhood.md#the-theorem).
The [interlacing theorem](rainbow-pairs.md#theorem) supplies a
nonbipartite component. Indeed a change of one side with the
other fixed gives a two-step walk between old and new sides.
Following the first side to the reversed pair produces an
even walk between adjacent members, hence an odd closed walk.

This is the problem of three ordinary colors with **intersecting**
misses, by marking all misses with a fourth color. Blanks on the
sixth layer are allowed.

## Which profile to choose

A four-set $A$ is rainbow if all four colors occur on the eight
sites $A+x$. Sort the four multiplicities in decreasing order.
The complete list in increasing lexicographic order is
$$
        2222,\quad 3221,\quad 3311,\quad 4211,\quad 5111.
$$
Join $A$ to the four-set $B$ left after deleting $A$ and one
exterior representative $t_i$ of each color $i$. On $B+t_i$
the three competitors are forbidden by the corresponding
disjoint sites $A+t_j$. This makes $B$ rainbow with these
same representatives and gives the reverse transition.

We can assume the absence of $2222$. When $3221$ occurs,
choose that member as the reference, in any component. For
the second result choose a member of **least** profile in
the specified nonbipartite component. If the minimum is
$5111$, the [matching cut](Rainbow-5111.md#the-result)
already gives 126 sites of each color. Otherwise the
minimum in this case is $4211$.

At a rainbow member only partial counts may be available.
Write $a,b$ for the number of colors already occurring at
least twice and at least three times, respectively. The
following necessary tests persist under the addition of
more representatives.

| Minimum | Required on a rainbow member |
|---|---|
| $3221$ | $a\le3$ |
| $3311$ | $a\le2$ |
| $4211$ | $a\le2$ and $b\le1$ |

The middle row describes the remaining test. For the first
row apply the rule to the whole board, since only a balanced
member would violate it. For the other rows apply the rule
just to members reached from the reference. No bound on
the largest profile is imposed.

## Enumerating the neighbors

Use the [four words and their symmetries](Limited-Rainbows.md#a-word-for-each-interior-point).
Take the reference $A=\{0,1,2,3\}$ with four exterior color
parts of the prescribed sizes. For each interior point $x$
write a word whose value at the transversal $t$ is the
color of $B_t+x$, with $B_t$ the neighbor from that choice.
Two different outputs $i,j$ of one word cannot have both
their $i$ and $j$ representatives unchanged. Indeed returning
from $B_t$ using $x$ in place of $t_i$ forces
$A-x+t_i+t_j$ to have color $j$. The other return would
force $i$ on this same site.

The [checker](minimum_profile.cpp) imports the word generator,
the permutations preserving the partition up to renaming and
the canonical sorted prefix test from [the earlier checker](limited_rainbows.cpp).
It uses its own profile test in both the word search and
the subsequent propagation. At each stage lists start from
the preceding lists. Fixing a color excludes it from all
disjoint sites, recursively processing new singletons.
For each column restrict the next word to the possible
values at that site. For a nonsingleton list also exclude
each choice that would violate the count test at $B_t$.
Intersect these word pools, impose sorted order, force the
word and keep canonical prefixes. A smallest sorted orbit
representative has smallest sorted prefixes, since adding
words to a smaller prefix and resorting cannot increase
its first entries.

With the four words fixed, scan the relevant members. At
each one test the present forced counts and each one-site
addition to them. Delete impossible choices and repeat
propagation to stability. For $3221$ it suffices to visit
stars with at least seven known sites and at least three
colors, as no single further assignment can give balance
otherwise.

For the component test, start at $A$ and follow **all**
transversals consisting of already forced entries. All four
representatives at each new member are forced by disjointness.
Restart the scan after changes. When every extension at every
reached member is fixed, the search has the entire component.
If then bipartite, it cannot be our chosen one. A partially
known bipartite graph alone gives no such exclusion.

## A price for a pair of incompatible choices

This part works on **any** finite graph with lists and a
specified color $c$. Count the fixed occurrences as $F_c$.
Combine each connected component on one common two-element
list into one group. An odd cycle is impossible. Otherwise
the group has two choices, the two orientations of its
bipartition. This includes an isolated vertex. Make every
remaining unresolved vertex a group of its own with one choice
per possible color. Let $d_v$ count occurrences of $c$ under
choice $v$ in its group.

For adjacent unresolved vertices and each common color,
join the two choices that would give this color to the two
vertices. Skip edges internal to a common binary component.
The resulting pairs $e$ are incompatible. Allow repetitions
and take arbitrary nonnegative integer prices $w_e$. For any
positive integer $D$ the number $n_c$ of occurrences satisfies
$$
 D n_c\ \ge\
 D F_c+\sum_{\text{groups }H}\min_{v\in H}
 \left(D d_v+\sum_{e\ni v}w_e\right)-\sum_e w_e.             \tag{1}
$$
Indeed evaluate each minimum at the actual choice. Each
price contributes at most once before the subtraction.
Zero prices recover the sum of the smaller sides of the
binary components plus the fixed count.

Here $D=65536$. The checker first uses zero prices, then
tries positive prices at even depths. To find useful numbers
it puts trial probabilities on each group and updates a
nonnegative fee on a pair by a step proportional to the sum
of its two extrapolated probabilities minus one. Within
each group it takes a step against the resulting costs and
projects back to the probability simplex. This search is
only a way of choosing numbers. At each test it rounds the
fees times $D$ to nonnegative integers and recomputes (1)
entirely with integers. No convergence or floating point
accuracy is assumed. Each price is at most $8192D$, and
there are at most $4\cdot792\cdot21/2$ pairs. All sums fit
in signed 64-bit integers.

Remove $c$ from consideration for this branch only when
(1) exceeds $89D$. If any color remains, split at one
unresolved site and try all its possibilities. Empty lists
and impossible profiles also close a branch. There is no
search cutoff. A complete coloring with fewer than 90 sites
of a remaining color would fail the assertion that there is
an unresolved site.

## Replay

Use GNU C++17 with assertions enabled. The source includes
the library portion of `limited_rainbows.cpp` at `1be07b424`.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra minimum_profile.cpp -o /tmp/minimum-profile
leancap-run /tmp/minimum-profile 3221
leancap-run /tmp/minimum-profile 4211
~~~

The four prefix counts include the nonempty levels, after
the pool filter, disjointness propagation and symmetry.
Calls include one root per full quadruple. The search counts
after the prefix columns can vary with the price heuristic.

| Profile | Words | Symmetries | Prefixes of lengths 1 to 4 | Calls | Largest tree | Maximum depth |
|---|---:|---:|---|---:|---:|---:|
| $3221$ | 1,284 | 48 | 65, 14,131, 417,221, 6,684,205 | 6,687,502 | 2,520 | 28 |
| $4211$ | 546 | 96 | 36, 3,075, 122,554, 189,775 | 191,254 | 555 | 14 |

Both rows pass. The [triple pricing proof](Triple-Pricing.md#the-sharp-bound-for-intersecting-misses)
settles the remaining component case with a faster search
using the same bounds.

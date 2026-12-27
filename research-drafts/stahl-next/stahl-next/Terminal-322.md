# A terminal component of exterior sizes three, two, two

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Assume the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
on a partial proper three-coloring of the five-sets on twelve
points. Suppose some component $J$ of active misses under swaps
has exterior class sizes $(3,2,2)$ and **no crossing**. Thus
for each deletion at each member of $J$, an entire exterior
class gives missed replacements. There is no bound on the
number of disjoint inactive partners.

**If $J$ has at least two members, at least 90 sites are
missed.** With six-set coverage this holds also for a singleton
$J$. In particular under coverage, below 90 every component
of exterior sizes $(3,2,2)$ must have a crossing to an active
miss. This profile has the largest possible number of
transversals at a miss.

## Small integer bounds

Use the notation and results of
[the two shadows](Swap-Shadows.md#what-a-missing-swap-costs).
Interchange colors 2 and 3 to have $b_2\ge b_3$.
Each $b_i\le4$ by
[the colored facet constraint](Swap-Shadows.md#components-without-a-crossing).
On a block with sizes $s,b$ and counts $f,d,g$ use
$$
 b+1\le f\le\binom{b+s}b,\qquad d\ge s+b(s-1),
 \qquad f+g\ge
 \begin{cases}
   \binom{b+2}2 & s=2,\\
   (b+1)^2 & s=3.
 \end{cases}                                                   \tag{1}
$$
Indeed the complementary $s$-sets are connected under
exchanges and cover the block. List them starting at one
set and adding neighbors of earlier ones. Each step can
supply at most one new point, which supplies at least $s-1$
new lower-shadow members. This gives the first two bounds.
The closed neighborhood of those $s$-sets consists of all
$s$-sets containing a lower-shadow member. For pairs this
gives all pairs. For triples there are at most
$\binom{b+3}2-(3+2b)=\binom{b+1}2$ pairs missing from the
shadow, so by Kruskal–Katona at most $\binom{b+1}3$ triples
outside the closed neighborhood. Subtracting gives (1).

For fixed $b,f$ use the smallest $d,g$ allowed in (1), with
$g\ge0$. Count sites by their four sizes on $S_1,S_2,S_3,R$.
The following bounds are from the two shadows, now with all
colors eligible.

| Profile on the first three blocks | Points of $R$ | Bound |
|---|---:|---:|
| $b$ | $r$ | $\prod f_j+\sum_i g_i\prod_{j\ne i}f_j$ |
| $s-\mathbf1+e_i$ | 0 | $g_i\prod_{j\ne i}d_j$ |
| $s-\mathbf1$ | 1 | $r\prod d_j$ |

On a repeated profile keep the maximum. Finally consider the
three profiles $b+e_i$ with $r-1$ points of $R$ as one group
when $r>0$. Increase their combined count if needed to reach
[the fixed-point bound](Swap-Shadows.md#components-without-a-crossing)
(1). These operations are monotone in the individual bounds.

The [integer calculation](terminal_322.py) loops over $b$ and
the three ranges for $f$ in (1). The table gives every $b$
where a total below 90 remains, and the coordinate minima
of $f$ among its remaining triples.

| $b$ | Triples left | Minimum coordinates |
|---|---:|---|
| $(0,0,0)$ | 1 | $(1,1,1)$ |
| $(0,3,2)$ | 5 | $(1,8,5)$ |
| $(0,4,0)$ | 3 | $(1,13,1)$ |
| $(0,4,1)$ | 9 | $(1,11,2)$ |
| $(1,4,0)$ | 6 | $(2,13,1)$ |
| $(4,1,0)$ | 7 | $(23,3,1)$ |

## The colored exchanges finish every nontrivial component

In four rows $R$ is empty. Use the
[colored exchanges](Swap-Shadows.md#components-without-a-crossing)
to obtain disjoint sites of the same color.

* At $(0,3,2)$ add in block 1 and delete in block 2.
  In the five-point second block the lower shadow contains
  every pair since there are at most two missing triples.
  In the four-point third block at least five pairs occur,
  including a disjoint pair. Use distinct added points.
* At $(0,4,1)$ and $(1,4,0)$ add in the block with $b_i=0$
  and delete in block 2. There the lower shadow contains
  disjoint triples. Indeed in the six-point block at most
  four four-sets are missing. A missing triple in the lower
  shadow requires three such omissions, and two distinct
  missing triples require at least five. Use distinct points
  in each of the other blocks.
* At $(4,1,0)$ add in block 3 and delete in block 1.
  There are at least 23 triples in the lower shadow on seven
  points by counting incidences with the four-sets. The
  Erdős–Ko–Rado bound for intersecting triples is 15. Again
  use distinct points in both other blocks.

At $(0,4,0)$ the fixed set $R$ consists of one point $x$.
The second block has six points, with at most two of its
four-sets missing from $F_2$. Its lower shadow therefore
contains every triple. All sites formed from $x$, such a
triple and a point of block 1 or 3 have the color of that
block, by the same exchange rule.

Now use sites omitting $x$ of block profiles
$(2,2,1)$ and $(1,3,1)$. None can use color 1 or 3, since
one can take a disjoint triple of block 2 and a disjoint
point of either specified block in the preceding construction.
These two layers have sizes 90 and 120. They admit a matching
of 90 disjoint pairs between them. Indeed their disjointness
graph is nonempty and biregular by permutations within blocks,
so Hall's condition holds on the smaller layer. Each matched
pair requires a miss, proving the bound.

## The isolated case

Here use six-set coverage. At the singleton $C$, the five
lists are full classes, all entries inactive. Group the five
points by their list colors, with counts at most four.
Permute the two classes of size two so the second count
is at least the third. With the exterior partition fixed,
these counts exhaust the cases up to relabeling points.
For every transversal $T$, all five sites $B+x$ for $x\in C$
are inactive by the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).

Use the [coloring formula](aligned_triple.py) from
[the aligned triple check](Aligned-Triple.md#finite-check)
with the inactive-degree bound **removed**. Set $C$ active,
its exterior classes as indicated, and the colored exterior
pairs between distinct classes to their forced colors.
Impose the five inactive sites at every transversal.
A disjunction over the counts sets every single exchange to
inactive inside the assigned class and to the extension color
outside it. Thus a coloring below 90 in this case satisfies
the resulting formula with the at-most-89 constraint.

Replay both parts with assertions enabled.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B terminal_322.py --checker /tmp/square_rup
~~~

The formula has 30,036 variables and 436,557 clauses. With
CaDiCaL 2.1.2 the independent [ordered RUP checker](square_rup.cpp)
verified 250,240 inferences proving unsatisfiability. The
option `--table-only` checks just the integer table without
a SAT solver.

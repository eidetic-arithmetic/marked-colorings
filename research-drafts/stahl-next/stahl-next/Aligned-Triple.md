# Ninety with three inactive partners

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Partially color the five-sets of twelve points with three colors,
different on disjoint sites. Assume each six-set contains a
colored site. At a miss, label each exterior pair by the color
on the other five exterior points, leaving it blank if those
five points are missed. A miss is active if three exterior
points form a rainbow triangle.

Assume [the two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Explicitly, at each active miss $C$ require the following.

* Each $C+x$ shows just one color. If two such colors differ,
  the exterior pair is labeled.
* For every $r\in C$ the replacements $x$ giving missed sites
  $C-r+x$ have at most one of these extension colors.

**If every inactive miss has at most three disjoint inactive
partners, there are at least 90 misses.** No restriction is
placed on active partners. The [example with no private faces](Monochrome-Swaps.md#the-theorem)
gives equality.

## The profiles

Suppose there are at most 89 misses. The
[three-partner reduction](Three-Partners.md#reduction-to-repetitions-of-a-single-color)
gives a partition into $X,Y,K,\{j\}$ of sizes $3,5,3,1$
and inactive misses
$$
                         Y,\quad C_a=X\cup(K-a)\quad(a\in K).
$$
The pair $C_a,Y$ has the [aligned witnesses](Twin-Witnesses.md#witnesses-at-one-edge)
in colors 2 and 3 at $j,a$. For each $x\in X$ the sites
$C_a-x+j,C_a-x+a$ have colors 2 and 3, so $Y+x$ shows
only 1.

For each $a\in K$ take the subset of $Y$ consisting of the
bad points for $C_a,Y$. Each subset has size at most two by
[the good-point bound](Witness-Propagation.md#the-two-sets-of-good-witnesses).
Their total size is at least three by
[the two-incidence exclusion](Two-Repetitions.md#at-least-three-opposite-bad-incidences).
For a good $y$ the sites $Y-y+j,Y-y+a$ have colors 2 and 3,
so $C_a+y$ shows only 1. For a bad $y$ the repetition is in
color 3 by the three-partner reduction. Thus $Y-y+a$ is an
inactive miss and $C_a+y$ shows 3.

Encode the subsets by five-bit masks. Sort the three masks
and use every permutation of the five positions, sorting
again after each permutation, to discard repetitions. This
gives 27 profiles. These permutations preserve all the
witness conditions because the points of $K$ play symmetric
roles and the same permutation of $Y$ is used in all rows.

## Finite check

Use [the generator](aligned_triple.py). It gives each site
exactly one value in $\{0,1,2,3\}$ with 0 a miss. The three
palette bits on a six-set are equivalent to occurrence of
the colors on its six facets. At least one must occur, and
the palettes on complementary six-sets are disjoint. This
includes every disjoint pair of sites, since the two unused
points can be split between them.

Partition the misses into active and inactive. Force activity
at every rainbow triangle by checking all six assignments of
distinct colors to its edges. Only this implication is needed
since the actual partition satisfies it. At an inactive site
limit the number of inactive disjoint sites to three. At an
active site force singleton palettes on extensions. A blank
exterior pair or a simultaneous pair of missed replacements
at the same deletion requires equality of these two palettes.
The formula uses one inclusion, sufficient on singletons.

Force the base witnesses and use a disjunction of the 27
profiles with their indicated conditions. Finally impose
a total miss budget of 89. Ordering some groups of sites
first in this counter imposes no further restriction.

With CaDiCaL 2.1.2 the [ordered RUP checker](square_rup.cpp)
verified 189,792 inferences through the empty clause on the
combined formula with 76,781 variables and 543,944 clauses.
This excludes all the profiles and proves the theorem.

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B aligned_triple.py --checker /tmp/square_rup
~~~

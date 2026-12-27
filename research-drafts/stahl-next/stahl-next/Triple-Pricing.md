# Pricing two and three rows before the fourth

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The sharp bound for intersecting misses

In a partial proper three-coloring of the five-sets of twelve
points, suppose the misses are pairwise intersecting. **There
are at least 90 misses.** Equivalently, in every proper
four-coloring each color is used on at least 90 sites. There
is no condition on six-sets.

For sharpness, take disjoint blocks of sizes five, three and
three and give each ordinary color the sites containing a
strict majority of its block. Break ties arbitrarily. The
misses use the spare point and $2,1,1$ points from the three
blocks respectively, giving $10\cdot3\cdot3=90$.

Give all the misses the fourth color. Suppose some color
occurs at most 89 times. A rainbow four-set sees all four
colors on its extensions, with multiplicities in decreasing
order called its profile. Use the
[rainbow transitions](Minimum-Profile.md#which-profile-to-choose).
No rainbow member has profile $2222$ by the
[balanced theorem](Balanced-Neighborhood.md#the-theorem),
or $3221$ by the
[minimum profile theorem](Minimum-Profile.md#the-results).
The same theorem shows that every nonbipartite component
must contain a $3311$ member. There is such a component by
[interlacing](rainbow-pairs.md#theorem).

Thus it suffices to take a reference member $A$ of profile
$3311$ in a nonbipartite component. Only $3311,4211,5111$
are possible anywhere. In particular **at most two colors
are repeated at any rainbow member**, even outside the
reference component.

## A table on pairs of words

Use the [four words and their symmetries](Limited-Rainbows.md#a-word-for-each-interior-point).
Number the points from zero. Let $A$ consist of the first
four points and take consecutive exterior parts of sizes
$3,3,1,1$ in colors $0,1,2,3$. For each of the nine choices
$t$ of four representatives let $B_t$ denote the remaining
four exterior points. There is one word per point $x$ of $A$,
with entries $f_x(t)$ giving the colors at $B_t+x$.

The row restriction says that two different outputs $i,j$
require distinct representatives in at least one of those
two coordinates. It leaves 1,006 words. A pair of words
refers to two different rows, allowing the words themselves
to coincide. Place a pair in the first two rows and leave
the other two free. For each color ask whether at most 89
uses are still possible. Record the colors not ruled out
in a four-bit mask.

The [checker](triple_pricing.cpp) propagates singleton lists
by deleting the forced color at all disjoint sites. It also
tests the bound on repeated colors at every rainbow member,
both for the current partial counts and after each one-site
addition. It deletes failing alternatives and repeats.
For speed the four counts are packed into four bits each and
the test is tabulated. All partial counts fit, since there
are just eight extensions. The fourth color may appear for
the first time in the one-site test.

On the resulting lists use the
[binary count](Balanced-Neighborhood.md#checking-the-counts)
and the [integer price bound](Minimum-Profile.md#a-price-for-a-pair-of-incompatible-choices),
using up to 96 iterations of the price search at a pair.
When no placed word uses colors 2 or 3, swapping these two
colors together with their singleton points preserves the
data. A bound for either then holds for both.

The 144 symmetries of the exterior parts transport each mask
with the induced color permutation, which can be read off
from the images of the four constant words. We compute one
sorted pair per orbit. Include every transported surviving
bit in both orientations of the image pair. An actual
deficient color must survive **all six** pair tests on
the four words, since any two rows can be placed first by
permuting $A$.

## Testing triples and finishing

Order the words by increasing total number of surviving
bits across all partners. This is only a search order.
Recompute the action on word indices and use the least
sorted quadruple in each orbit, with canonical prefixes
as in the pair test.

Keep a possible deficient color only when its bit is present
in every pair of the current prefix. At length three require
that some fourth word, at least as large as the third, can
pass all three additional pair tests for this bit. This
amounts to intersecting three sets of possible partners.
Here a repeated word is available only if the corresponding
diagonal test passes.

Apply the same propagation and lower bounds at the triple,
now with up to 128 price iterations. Then place each possible
fourth word. After another global scan use the
[component search](Minimum-Profile.md#enumerating-the-neighbors),
with the surviving bits as targets. In particular a fully
specified bipartite component cannot be the one chosen.
The search uses the same integer price bound and branches
over all remaining colors at a selected site. No iteration
limit is used as a ground for pruning. A completed coloring
with a deficient target color would fail the assertion that
an unresolved site exists.

## Replay

Use GNU C++17 with assertions enabled. The source imports
the two checkers in
[the minimum profile proof](Minimum-Profile.md#replay)
at revision f3d1f8f44.

~~~sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra triple_pricing.cpp -o /tmp/triple-pricing
leancap-run /tmp/triple-pricing
~~~

The run gave the following counts. The lengths one through
four count prefixes visited in the second ordering. Calls
include the roots of the component searches.

~~~text
length 2 tested 5338 priced 4243 retained 2496
length 3 tested 329436 priced 324294 retained 40
prefixes 29 2496 329436 236 calls 681 largest 297 depth 12
~~~

The price search can depend on floating point arithmetic,
so the counts can vary. All decisions using prices are by
the exact integer bound. The run completed without any
deficient coloring, proving the claim.

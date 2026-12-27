# A short projection on thirteen ordinary points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On thirteen ordinary points and three reserved points, use the
[ordinary labels and pair bounds](Upper-25-Palette-Growth.md#theorem)
at $m=13$. Thus $|P(E)|\le6+h(E)$ where $P(E)$ is the set of
names used on allowed ordinary sites avoiding the pair $E$ and
$h(E)$ counts rows in $E$ together with the three reserved
points. Suppose there are four rows of size four, their ordinary
projections are pairwise disjoint of size at least two,
and their total incidence with the three reserved points is at
most six. Then at most eight names occur on the ordinary sites.
At a singleton outside the size-two projections at most seven
names occur off that point. If two points have the same nonempty
row memberships, their two singleton palettes cannot both be the
full eight-name palette.

## Reducing the exceptional singleton

Delete a point $x$. On the twelve remaining points, a point $y$
is in at least $|P(x)|-6-h(\{x,y\})$ of the relative color cores.
The sum of the possible allowances is at most one. Run the
[core degree enumeration](upper25_palette_growth.py) at order
twelve. We use the [individual filters](Upper-25-Palette-Growth.md#core-degree-test)
there. Writing $|P(x)|=6+d$, we have $12d-1\le5(6+d)$, so
$d\le4$. Hilton–Milner applies since $12>10$ and the forest
tests are used only when the surviving order is at least ten.
Allow three disjoint ordinary rows, the most that fit.
With zero slack the only numerical possibility for
$|P(x)|\ge8$ is four singleton cores and four cores of size five.
With slack one there are also the cases of four singleton cores
and sizes $4555$, or three singleton cores, four size-five
cores and one empty core. In each case $|P(x)|=8$.

In either case with four singleton cores take eight points
avoiding all their centers. The other four colors cover at most
seven sites there. At most three forbidden ordinary quadruples
omit at most twelve further sites, less than the 56 five-sets.
Thus $|P(x)|\ge8$ occurs only at a point $x$ of a size-two
projection $xy$, and only with the empty core and the four
single-site colors. Its three singleton centers are distinct.
Otherwise at least ten points avoid them, where one empty-core
name and four individual sites cannot cover the complementary
pairs. Even after omitting sites containing the ordinary rows,
more than four complementary pairs remain. At every point off
$x$ the core degree is exactly two except for $y$, which has
degree one, by the sum of the core sizes.

Suppose now that $N=|P(\varnothing)|\ge9$. If every singleton
palette has size at most seven, apply the same degree test at
order thirteen to the original labeling. Its only remaining
case even with slack one has four single-site colors and five
singleton colors, impossible on the eight points avoiding their
centers. Thus there is a short-projection point
$x$ with $|P(x)|=8$. All further labels occur only on sites
containing $x$. Merge them into one. This preserves properness
and cannot increase any pair palette. Thus it suffices to
exclude the case of one extra name.

## The 47 shapes

In the exceptional local case, number the four colors on one
site each. A singleton center other than $y$ lies in one of
these four sites, and $y$ lies in none if it is itself a center.
Every point that is not a center lies in two of the sites, except
that $y$ lies in one when it is not a center. Record the
memberships of the centers, the membership of $y$ when applicable,
and the multiplicity of each of the six two-name membership types
for the other points. Enforce five points in each site and take
one representative under permutations of the four names. This
gives 47 patterns, including any in which two named sites coincide.
Exactly two patterns have a coincidence. Discard them since a
site has just one label. Each test thus uses 45 refutations.

Fix a pattern at points $x,y$. In each of the tests the ordinary
names off $x$ are the four one-site names, the three singleton names
and one remaining name. A site off $x$ different from the four
specified sites can use that last name or a singleton name whose
center it contains. On sites through $x$ add $j$ extra names in
the global test. For the equal-full-palette test take $j=0$ and
require every name also to occur off $y$. A pair of points with
identical nonempty row memberships that has full palettes must be
one of the short projections, since only their points can have
an eight-name singleton palette.

## Verification

Allow disjoint ordinary quadruples and short projections outside
$xy$, up to three more rows in all. Other projections do not change
ordinary coverage or pair allowances, and are not needed in the
formula. There are at most two further short projections. If there
are two, the fourth row must be a full ordinary quadruple, since
the three short projections already use all six allowed marked
incidences. Encode both conditions, allowing all assignments that
satisfy them. A selected ordinary quadruple permits omission of
any site containing it.

Impose proper single labels on the retained ordinary sites and
introduce an upper palette for every pair, containing every label
actually used off that pair. Its cap is six plus the allowance for
that pair. The upper palettes need not be exact. The constraints
therefore include the actual labeling whenever it exists.

Run `leancap-run python3 -B upper25_palette_thirteen.py` with
python-sat 1.9.dev27. The [checker](upper25_palette_thirteen.py)
uses Glucose 4 and independently replays the refutations by unit
propagation with MiniSat 2.2. An optional argument `0`, `1` or `2`
selects the number of names occurring only through $x$. The first two tests
suffice. The third checks two extra names before merging.

| Extra names | Patterns | Checked unit-propagation additions |
|---:|---:|---:|
| 0 | 47 | 25,865 |
| 1 | 47 | 15,120 |
| 2 | 47 | 18,274 |

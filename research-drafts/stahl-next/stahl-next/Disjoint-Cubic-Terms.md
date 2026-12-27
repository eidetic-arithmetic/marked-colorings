# Disjoint cubic terms are forced on every matching

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## One cubic term tests all the others

Color the $m$-sets of $2m$ points antipodally by a polynomial
of degree at most three over $\mathbb F_2$ in the point indicators.
On a matching cube let $\mathcal T$ be the triples of directions
with nonzero cubic coefficient.

**Under failure of the one-change conclusion, on every perfect
matching $\mathcal T$ is nonempty and each of its triples has
a disjoint triple in $\mathcal T$.** In particular it suffices
that on one matching a nonzero cubic term meet all the others.
The statement also excludes every matching with an intersecting
system of cubic terms.

More generally let $D$ consist of six points with a nonzero
third difference along some three disjoint exchanges on them.
Then **on every matching outside $D$ there is a nonzero cubic
term**, without any need to specify which matching was used on
$D$. The third difference is independent of all selected points
off $D$ by the degree bound.

## Proof

Suppose the one-change conclusion fails. For every fixed triple
$R$ in $D$ there can be no monochromatic geodesic between
complementary choices off $D$ with $R$ held fixed. Indeed, from
its terminal choice $x$ every geodesic changing $R$ to $D-R$ on
the six points must have three changes. Otherwise appending it
would give a one-change path to a complement. Thus
$$
           h(T\cup x)=h(R\cup x)+d(T,R)
                   \pmod2\qquad(T\in\tbinom D3).
$$
The right side is affine in the point indicators of $T$,
contrary to the nonzero third difference.

If a matching outside $D$ had no cubic term, for every row
$R$ all its sections with fixed pair counts would be quadratic
in the singleton choices by the
[cubic coefficient test](Matching-Sections.md#a-cubic-test-and-parallel-classes).
The [matching theorem](Matching-Sections.md#the-theorem) and
the preceding paragraph would force opposite colors at every
two complementary transversals in every row. Antipodality of
the original coloring would then give
$$
                    h(R\cup x)=h((D-R)\cup x)
$$
for every triple $R$ and every transversal $x$ off $D$.
This too makes the third difference zero, since the eight
terms on the cube in $D$ cancel in complementary pairs.

Taking $D$ from any cubic term proves the disjointness
assertion. An entirely quadratic matching cube is already
excluded by the matching theorem and coefficient test.

## A further condition on the six-point restriction

There is an endpoint version not requiring quadraticity off
$D$. On any given choice $x$ off $D$, among the eight triples
of a matching witnessing a nonzero third difference on $D$,
an odd number of the four complementary pairs have opposite
colors. By antipodality these are exactly the pairs of rows
where $x,\bar x$ have equal colors. The argument above shows
that **none** of these equal-color pairs of endpoints admits
a monochromatic geodesic in its row. This is required for
every $x$ simultaneously.

# A pair and a triple on fourteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Put unit weights at distinct $x,y$ on fourteen points, leaving
twelve ordinary points. Prescribe four rows as follows.

* Protect an ordinary pair $R$, a triple $S$ with at least two
  ordinary points, and a four-set $T$.
* Prescribe one further four-set meeting the marks. Denote its
  ordinary part by $Q$.
* The four ordinary parts are pairwise disjoint. When $|Q|=2$,
  both $S$ and $T$ are ordinary.

Give each five-set demand one plus its weight minus the number
of rows it contains, requiring disjoint palettes at disjoint
sites. **At least eight names are necessary.**

## Through size five

Suppose there are $b=7$ names. Use the
[signed chains and permitted signs](Upper-25-Two-Marks.md#the-permitted-signs)
on the ordinary points with symbols for the names and $R,S,T$.
Use widths $3,2,1$ respectively, so $+S$ for example requires
$B\cap S=\varnothing$ and $|A\setminus S|\le2$. At size
$s=|A|+|B|$ the chain dimension is $d=b+5-s$.
Give priority to a cone to $S$ if it has a single sign whenever
using row cones.

Follow the [pair proof](Upper-25-Short-Row.md#large-faces-and-row-permissions)
through size five. Here are the details of its applicability.

* Every ordinary seven-set contains an allowed five-set since
  at most two rows fit. A blocked six-set $E$ contains $R$
  and one of $S,T$. Label this side by $R$ and extend the
  corresponding permission to subfaces as in that proof.
  A new positive sign requires $A$ to contain $E\setminus R$.
  If $|A|=4$ it contains the other row, giving a row cone.
  For $|A|\ge5$ the sign on $R$ is unique.
* Use the [large faces](Upper-25-Two-Marks.md#the-large-faces)
  and [positive-facet convention](Upper-25-Two-Marks.md#a-positive-facet)
  as in the pair proof. At sizes six and five, without a row
  cone the only nonclear case has both signs on $R$ and
  neither sign on $S,T$. These last two absences persist on
  enlargement, so the
  [double pair calculation](Upper-25-Short-Row.md#the-last-three-sizes-with-a-double-pair-sign)
  applies unchanged.

In particular, above a face with nonempty negative side
which cannot enlarge to have negative side $Q$ of size two,
no size-six chain has all $b$ positive names. A size-five
chain without a row cone is zero or uses the double pair
calculation, omitting the $b$ positive names together with
$+R$. Use the reversed statements for negative names.

## The two double signs

At size four a row cone is used whenever available. The new
case without such a cone has two pairs $A,B$ avoiding $R,S$,
both signs on $R,S$ and neither on $T$. The incoming chain
$Z$ is a $b$-cycle on the signed names and $R,S$.

Neither pair equals $Q$. Indeed if $A=Q$, then $A$ misses
the ordinary four-set $T$, so $B$ must miss $T$ as well or
$-T$ is permitted. Outside the four disjoint ordinary parts
there would be only one point for $B$.

For each of the eight points $i$ outside $A\cup B$, choose three
names $W_A(i)$ at $A+i+x+y$, or two if the extra row occurs.
Do the same with $B$. No protected row can occur since $R,S$
each have at least two ordinary points, and $T$ has no sign.
There is at most one two-name list among the sixteen. Indeed
$Q$ would have just one point missing in the corresponding
pair. If this happened on both sides, $Q$ would have size two,
split between $A,B$, and neither could be completed by a free
point. Orient so that all $W_B(j)$ have size three.

Consider the ridges in $Z$ with row signs $+R,-S$ and $b-1$
ordinary names. In each such ridge, for some free points
$i,j$ the negative names avoid $W_A(i)$ and the positive
names avoid $W_B(j)$. Moreover **either $j\notin R$ or
$i\in R$**.

Indeed each immediate enlargement uses a cone to $S$, which
now has a single sign. Thus a contributing ridge comes through
a cone to $-S$ from a size-six term on $+R$ and $b-1$ names.
There are no extended permissions here. A blocked six-set would
have to contain $A$ and avoid $B$, or conversely, to give such
an extension. One through $R,S$ has only one point outside
these rows. One through $R,T$ would force one pair inside
$T$ and the other disjoint from it.

* For additions $+i,-j$, permission of $+R$ requires
  $j\notin R$, and both exclusions follow from the palettes
  $P(A+i),P(B+j)$.
* After two positive additions $+R$ requires an added point
  $i\in R$. After two negative additions both new points avoid
  $R$, so take one as $j$. In either case $+R$ has a single
  sign. A cone to $S$ could supply no such term, since it
  would insert $S$. The symbol $T$ is already absent.
  Thus the size-six term must come from a size-seven term
  with $b-1$ ordinary names alone, by a cone to $+R$.
  If the size-seven face extends both original pairs,
  its palettes give the desired exclusions.
* Otherwise the size-seven face has sides five and two.
  Suppose the pair is $B$. A flag supplying the term cannot
  grow by positive points only. For the last such point $j$
  the first $b-2$ labels would avoid the three names of
  $W_B(j)$. If the pair is $A$, the reversed argument
  could have a two-name list at the last point $i$. But
  then $i\in Q$ and before adding it the side has at least
  seven points outside $Q$. The preferred allowed site
  avoiding $Q$ makes the label repeat. Thus the smaller
  side grows somewhere along the flag. Use its first added
  point for the missing index $j$ or $i$. All opposite labels,
  including those earlier in the flag, come from sites
  avoiding that enlarged pair. This proves both exclusions.

In particular the ridge with $b-1$ positive names and these
row signs is impossible, since $|W_B(j)|=3$. Hence $Z$ has
a filling in the permitted complex. Use a cone if an ordinary
name has a single sign. Otherwise a full sphere on $b-1$
ordinary symbols and $R,S$ is the only possible obstruction
by dimension, and the missing ridge rules it out.

## Choosing the order

There is a four-set $E$ of names hitting all $W_A(i)$ and
containing no $W_B(j)$ for $j\notin R$. Of the 35 choices,
each triple on the first list excludes one, and each of the
six triples on the second list excludes four. This costs at
most 32 unless there is a two-name list $D$ on the first
side, which excludes five choices and brings the bound to 36.

In this last case there are at least two repeated charges.
If a second-side triple misses $D$, both four-sets outside
$D$ through it are counted twice. Otherwise all six triples
meet $D$. Repeated triples suffice at once, so suppose them
distinct. If four pass through one name of $D$, their eight
other entries among six names yield at least two pairs of
triples sharing two names. Otherwise three pass through each
name of $D$ and none through both. Each group has six other
entries among five names, again giving two such pairs.
Each pair shares a charged four-set. Even if the two shared
four-sets coincide, that four-set has at least three charges.

Order $E$ first, beginning with a chosen hit for each
$W_A(i)$ with $i\in R$. This uses at most two initial
positions. For all the indices allowed in the ridge calculation,
$$
              \min W_A(i)<\max W_B(j)
$$
in this order. Indeed the right side is outside $E$ for
$j\notin R$, and otherwise the left side is among the first
two positions while $W_B(j)$ has three names.

## Filling and completion

In any filling of $Z$ the coefficients on facets with all $b$
ordinary signs positive are constant as the two row signs
vary. Indeed $Z$ has no ridge carrying all $b$ positive names,
since each size-five contribution uses a row cone and the
size-six convention applies. The same holds for negative
ordinary signs.

Keep row signs $+R,-S$ and join the all-positive ordinary
facet to the all-negative one by flipping ordinary signs in
the chosen order. At each crossed ridge, earlier names have
negative signs and later ones positive. A contribution to $Z$
there would force $\min W_A(i)\ge\max W_B(j)$, since
$W_A(i)$ avoids all earlier names and $W_B(j)$ all later
ones. Hence every crossed ridge is missing. Thus the two
constant coefficients agree. If they are one then all signs
are permitted and we add the full sphere. In either case we
have a filling **omitting both types of facets**. Use the
opposite choice on reversal.

Finish with row cones whenever available. The remaining
possible obstructions at sizes below five have all $b$
ordinary symbols and the following double rows.

* At size four one of $R,S$ has both signs.
* At size three both $R,S$ have both signs.
* At size two all three rows have both signs.

In each case both sides are nonempty, by the widths. Orient
with negative side unable to reach $Q$ of size two. For
two pairs or two singletons use the
[earlier orientation](Upper-25-Two-Marks.md#completion).
With sizes three and one take the triple negative. With
sizes two and one take the pair negative unless it equals
$Q$, in which case the singleton lies outside $Q$.

Read the facet with all ordinary signs positive and any row
signs, using $+R$ if $R$ occurs. Row cones cannot add ordinary
names. The new size-four fillings omit the desired terms.
The size-five fillings with a double pair omit them as well,
and every remaining contribution would require a size-six
term with all $b$ positive names. Thus the incoming cycle is
zero and we take zero. All lower cases without a row cone
are zero by dimension. This gives the impossible signed
chains on only ten symbols, proving the theorem.

## The three profiles on fourteen points

Use the [opposite-prescription setting](Upper-25-Overlap.md#result)
at $l=14$. Assume each point belongs to at least one plus
its weight many prescriptions, with at most one double weight
and the remaining positive weights single. The following
profiles with seven ordinary names are impossible.

| Weight | Row sizes |
|---:|---|
| 2 | 4444 |
| 3 | 23444, 24444 |

For the first profile use [two marks](Upper-25-Two-Marks.md#theorem).
Some four-set meets the marks. The ordinary parts are disjoint
by equality in the total incidence count, so the six-set
condition holds.

For weight three pay one unit by an incident row, dropping
that row and the unit. This only weakens demand. The sum
of the excess incidences above one plus the weight is zero
for $23444$ and one for $24444$. It cannot increase at any
point in this operation. Thus for $23444$ the remaining
ordinary parts are disjoint. In either case, when the
remaining rows have sizes $3444$ or $4444$, every ordinary
six-set contains an allowed site. Indeed it cannot contain
three rows with so few repeated points, and two rows in a
six-set would meet.

* If the pair meets the marks, pay it. A remaining four-set
  meets the remaining marks. Otherwise the remaining marked
  points originally occurred only in the pair and possibly
  the triple. Each would have to be originally single and
  in the pair, leaving no place there for the paid point.
  Apply two marks.
* If the pair is ordinary and the row sizes are $24444$,
  pay any four-set at a marked point, choosing the double
  point if present. The two remaining units are distinct
  and some four-set still meets them. Apply the
  [short row theorem](Upper-25-Short-Row.md#theorem).
  For $23444$ the same proof works by paying the triple
  if it carries a mark whose payment leaves distinct units.
* This leaves $23444$ with an ordinary pair and either an
  ordinary triple or one carrying just the single mark in
  the presence of a double. In the latter weight pattern,
  whether or not the triple carries the single mark, the
  double point belongs to all three four-sets. Pay one of
  these also containing the single mark, at the double
  point. One of the remaining four-sets now contains just
  the double point among the two residual marks. Use it as
  the extra row and apply the theorem above.
* With three distinct marks the triple is now ordinary.
  Each mark misses exactly one of the three four-sets.
  If two marks miss different rows, retain those marks and
  pay the third by an incident row. At least one of the two
  rows missed by the retained marks remains, meeting just
  one of them. Use this row as the extra row. Otherwise all
  three marks miss the same row. Pay a row meeting all three
  and use the other such row as the extra row. In this case
  the extra row has two ordinary points and the protected
  triple and four-set are ordinary. Both cases meet the theorem.

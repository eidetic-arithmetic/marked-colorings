# A prescribed pair with two units

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use [two marks](Upper-25-Two-Marks.md#theorem) at distinct
points $x,y$ on $l\ge14$ points. The same lower bound $l-6$
holds for the following prescriptions.

* Protect at most two rows of size four and one row $R$ of
  size two meeting the ordinary points.
* As before one extra row may contain a mark and at least two
  ordinary points, having size three or four. Denote its
  ordinary part by $Q$.

Here there is **no six-set condition**. In particular an ordinary
pair may be disjoint from an ordinary four-set.

## Large faces and row permissions

Use the [ordinary palettes and the signed chain rules](Upper-25-Two-Marks.md#the-permitted-signs)
with $m=l-2$ and $b=m-5$. Continue to use width $5-|R|=3$
for the sign of the pair. If an ordinary six-set $E$ contains
no allowed site, label its side by the pair symbol. Allow
this sign also on all subfaces, that is, toward $A$ when
$$
                    A\subseteq E,\qquad B\cap E=\varnothing.
$$

Indeed every ordinary seven-set has an allowed site. Deleting
one point per contained prescription suffices unless all three
protected rows are contained, in which case two of them meet
and two deletions suffice. Every such blocked six-set contains
the ordinary pair, since any two four-sets in it meet. It
also contains a four-set meeting $R$ in at most one point.
Otherwise all contained rows would have a common point.

The extra permission changes nothing where the proof uses
faces with no row cone. For it to add a positive sign, $A$
must contain $E\setminus R$. When $|A|=4$, it meets the
indicated four-set in at least three points and $B$ misses
that four-set. This gives a row cone. When $|A|\ge5$, $A$
meets $R$, so its sign is unique. Use the original labeling of
large faces with the additional rule for a blocked six-set.
There is no conflict along a flag since that six-set contains
$R$. In the labeling preference for sites avoiding $Q$,
seven points outside $Q$ now suffice.

## The last three sizes with a double pair sign

At sizes $s\ge7$ use [the previous proof](Upper-25-Two-Marks.md#the-large-faces).
The pair cannot have both signs without a row cone there.
At sizes six and five use a row cone if present. Use the clear
face rules of the earlier proof, including the
[positive-facet calculation](Upper-25-Two-Marks.md#a-positive-facet).
In that calculation seven points outside $Q$ are available
when needed. Indeed before the last one or two additions there
are at least $m-3$ positive points and at least one point of
$Q$ still missing. Thus all size-six chains with nonempty
negative side omit the facet on the $b$ positive names unless
the negative side is $Q$ of size two, apart from the double
pair case checked next.

Without a row cone the only nonclear cases at these sizes
have $R$ in both signs. Both sides then avoid $R$. In particular
a triple side $D$ still excludes at least two names via
$D+x+y$. The pair cannot fit there since it has an ordinary
point. At size six the two sides are triples and at least one
excludes three names. Thus if the ordinary palettes agree the
total number of symbols is at most $(b-3)+1<b-1=d$. Otherwise
cone to a one-sided name. These fillings omit the all-positive
ordinary facet since the negative side excludes at least two names.

At size five take $A$ of size three and $B$ of size two.
We have $|P(A)|\le b-2$, so filling is again possible.
If $B\ne Q$ or there is no extra row, arrange to omit the
facet on the **$b$ positive names together with $+R$**.
Use sign reversal at the opposite face. The only case to
check is $P(B)$ full, when we cone to a positive name outside
$P(A)$. We must rule out an incoming term with $b-1$ positive
ordinary names and $+R$.

* In a negative enlargement with $+R$ permitted, $B+i$
  still avoids $R$. The site $B+i+x+y$ excludes at least two
  names.
* In a positive enlargement $+R$ requires $i\in R$.
  The sign is unique and its cone could give such a term
  only from an incoming ridge of $b-1$ positive ordinary names
  at $(A+i,B)$. For every still free $j$ the site $B+j+x+y$
  cannot contain $R$. Indeed it misses $i$. The other protected
  rows have no signs on these faces. Thus a negative enlargement
  at $B$ excludes at least two names. In a positive flag the
  first $b-2$ labels would avoid the site for the last point
  $j$. That site must therefore contain the extra row. This
  gives $j\in Q$, and the last label repeats by the same
  seven-point count as above.

This proves the desired omission.

## Completion

Continue with row cones, or zero when the incoming chain
vanishes. At sizes four and below, when no row cone exists
the number of possible symbols is at most $d$. Equality
requires either size four with $R$ in both signs, or sizes
one and one with all three protected rows in both signs.
At size four the two sides may now have sizes three and one.
In that case orient with the negative side of size three.
In the other cases choose the
[earlier orientation](Upper-25-Two-Marks.md#completion).
Thus no enlargement with negative side of size two has this
side equal to $Q$.

Read the facet with all $b$ ordinary signs positive and
with $+R$, using any signs of the remaining rows. A row cone
can add only a row symbol. At size six no chain above this face
has all $b$ positive names. At size five, besides row cones
and zero, the new fillings with $R$ in both signs omit the
specified facet when $B$ has size two, and lack all $b$ positive
names when $B$ has size three. Thus the facet is absent at
every possible obstruction. This gives the zero incoming
chains needed above and proves the theorem.

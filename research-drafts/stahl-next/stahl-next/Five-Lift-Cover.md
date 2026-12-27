# Four-set covers of the recorded pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

The [eleven-point profile](Five-Lift-Direct.md#theorem) is
**impossible for arbitrary nonnegative integral weights**. There
is no further restriction on the four weights in $X$, the weight
at the double entry $d$, or the number of points outside $X\cup P$.

The case of an unmarked point in $X$ is already proved by
[direct activity and parity](Five-Lift-Direct.md#applying-the-comparisons).
If there is a point of weight one we can use a shorter computation,
starting with just the 44 partitions remaining in the
[middle-pair test](Five-Lift-Marked.md). The full argument below
works with all 5,525 partitions, independently of that reduction.

## Two extreme first columns

Choose a point $1$ in $X$ of positive weight and set $p=1+e_1$.
Keep the same trimmed names on all active sites throughout.
The first column $V_1(S)$ of an active four-set has size $p$.
The list $L(F)$ of an active pair consists of the $p+1$ names
left over after the site $F\cup(X-1)$, among the $3+e(X)$
row and absent names. As before, disjointness of $F$ and $S$
implies $V_1(S)\subseteq L(F)$.

Here are the counts for the
[comparison argument](Five-Lift-Marked.md#choosing-the-middle-pair)
at any $p$. Columns $1,j$ over active four-sets avoiding an active
triple together use at most $p+1+e_j$ names. Compare first
columns first. At a $\beta$ variation the two varying first columns
must differ. Otherwise both equal the fixed first column for the
comparisons to change. Every varying later column $j$ avoids
those $p$ names, so the two-column bound at an active triple
in the fixed four-set forces the varying entries in that column
equal. Thus the varying first columns fill the common list of
size $p+1$ on each pair of the fixed side. The fixed later
columns avoid that list, and the varying later columns all meet
it by the same bound.

At a $\gamma$ source the two lists are distinct. Indeed take the
active triple on the size-three side. The first columns varying
opposite it fill its list. The fixed four-set for the other
variation also avoids the triple and has later columns avoiding
the other list. Equal lists would require at least
$(p+1)+(1+e_j)$ names at the two-column test. The
[ordered lists are determined on each size-four subface](Five-Lift-Faces.md#the-comparison-signs)
as before. In particular the size-two side extends to a triple
on whose pairs the same list occurs. Every active four-set
containing the original triple avoids a pair of the new one, and
the first columns in the variation toward the new triple fill its
list. The [ordered-list projection](Five-Lift-Parity.md#keeping-the-ordered-lists)
and the [twelve-entry spaces](Five-Lift-Marked.md#three-disjoint-sets-of-comparisons)
therefore apply unchanged.

For a list $H$ put the $p+1$ different $p$-subsets of $H$ ahead
of all other first columns. Designate any two of them as the
greatest and least in this preferred group. On a tie at the
greatest prefer a second column avoiding $H$, and at the least
prefer one meeting $H$. Complete this to any total order comparing
first columns first.

If $H,J$ occur together at a $\gamma$ source, consider the
variation with fixed side labeled $H$. The fixed first column
is contained in $J$ by the pair bound. Outside the preferred
group it would lose to both varying first columns. At either
extreme it would always win or always lose, even on a tie, by
the avoidance and meeting properties above. Thus **$H\cap J$
is an interior $p$-subset of $H$**, namely the fixed first column.

## Choosing a comparison for each active four-set

Write $C=R_3$, $U=C\cup\{d\}$. The recorded pairs are those of
$U$, partitioned by their lists $L$. Inactive pairs have mutually
distinct dummy labels, each different from every actual list.
Call a block $H$ essential if the
[twelve-entry test](Five-Lift-Parity.md#twelve-directed-entries)
on the remaining blocks and an empty block cannot give a symmetric
array with odd sum above the diagonal. We will seek such a block
for each partition passing the initial twelve-entry test.

In particular **some comparison involving $H$ has a nonzero
contribution** for every choice of the first-column order. Indeed
take the tournament with $H$ first, then all other blocks in the
test order, then all unrecorded lists. If $H$ never contributes,
the remaining terms would pass the test. This also rules out a
dummy $H$, since a dummy is never used in a comparison. Here and
below the same letter denotes a block and its list.

Consider all active four-sets $S$ for which the first column
$V_1(S)$ is **not contained** in $H$. Each such $S$ covers the
recorded pairs of $H$, meaning that it meets every one. Otherwise
the [pair bound](Five-Lift-Faces.md#the-comparison-signs)
would put $V_1(S)$ inside $H$. Start a list of possible $S$ with
all four-sets of $P$ covering those pairs.

For each candidate $S$, suppose that it is a genuine such active
four-set. Choose the two extremes so that **$V_1(S)$ cannot be
contained in any $J$ compared with $H$**. Indeed each such $J$
has just one name outside $H$. If $V_1(S)$ contains at least two
outside names, any choice works. Otherwise it contains $p-1$
names in $H$. Put the only two $p$-subsets of $H$ containing
these $p-1$ names at the extremes. An interior subset cannot
contain them all. In particular $S$ must cover every recorded
pair of $J$.

## Two restrictions on a source

Take a source of $\gamma$ with positive side $A$ of label $H$ and
negative side $B$ of label $J$. One side has size three and the
other two. All pairs on the two sides are active with their
respective labels. We use the two opposite witnesses for
$\beta$ from the [comparison construction](Five-Lift-Faces.md#the-comparison-signs).

1. **Two disjoint triples.** The $\beta$ pointing toward the
   pair comes from a face of sizes three and three, since in
   sizes four and two only the four-set can be fixed. Thus the
   pair extends to a triple disjoint from the other side, with
   every pair in that triple active and carrying the pair's
   label. The two disjoint triples meet $S$ in **two points
   each**. Indeed the pair bound makes $S$ meet every pair in
   each triple. Two points per triple already exhaust $S$.
2. **Another candidate.** Use the $\beta$ pointing toward $B$.
   The two varying four-sets on the other side both contain $A$
   and avoid $B$. Their first columns have union $J$. Since $J$
   and $H$ are distinct lists of the same size, at least one of the
   varying four-sets $T$ satisfies $V_1(T)\not\subseteq H$. Thus
   a genuine candidate $T$ contains $A$ and misses $B$.

The second restriction also shows there is at least one genuine
candidate to begin with. Indeed every nonzero contribution for
$H$ needs a source, and this restriction uses only the distinctness
of the two lists. The sets $T$ are sought on the current candidate
list, using the same first columns in every test.

## The linear check

For each surviving candidate $S$, test for the symmetric array of
odd parity using the tournament above. For terms other than those
involving $H$, keep the previous twelve-entry spaces. For the
ordered choices $(H,J)$ we compute smaller spaces from the
[projection onto the row symbols](Five-Lift-Parity.md#keeping-the-ordered-lists).

Allow a separate bit at every clear source $(A,B)$ of sizes three
and two in either order, applying the preceding restrictions.
Check labels of pairs in $U$ on both sides and in the extension
to two triples. Pairs outside $U$ need no label check. The
contribution of a source bit is computed as follows.

* At each clear size-four subface record a one in the equation
  for this signed face. The total at every such face must vanish
  for this ordered choice.
* At a nonclear size-four subface cone to the first permitted
  row sign in row order $R_1,R_2,R_3$. At each of its size-three
  subfaces again use the first permitted row sign if present.
  We are reading the edge with signs $+R_1,+R_2$, so retain the
  term exactly when the two signs used are these, in either
  order. For each retained term add one at every directed entry
  $(x,y)$ of distinct points of $C$ with $x$ positive and $y$
  negative in the size-three face.
* Require even total parity of the twelve entries, as in the
  [comparison flip](Five-Lift-Parity.md#twelve-directed-entries).

All operations are binary. Separate unrecorded $J$ have identical
relaxed tests, so a single copy suffices. The sum of their allowed
vectors still belongs to the same subspace. Apply the usual
symmetry and odd-parity test to the sum of all the spaces.
If it fails then $S$ cannot be genuine. Delete all failed
candidates simultaneously and repeat.

## Replay

Run `leancap-run python3 -B five_lift_cover.py --all`.
The [checker](five_lift_cover.py) uses the
[partition generator](five_lift_marked.py) and its binary
elimination. Points $0,\ldots,3$ form $C$, point $4$ is $d$,
and the remaining three private points of each of the first
two rows are $5,6,7$ and $8,9,10$, respectively. Try blocks
in decreasing order of size, breaking ties by enumeration order.
Skip nonessential blocks. A block works if the candidate list
becomes empty. If a list stabilizes while nonempty, try the
next block.

Permuting the private points within each of the first two rows
preserves all tests. Thus for $S$ we keep representatives by
the two counts on these rows' private triples and the exact
intersection with $U$. When testing whether some remaining
$T$ contains $A$ and misses $B$, allow every member of its
orbit. All source bits still use the actual points. An ordered
comparison whose previous twelve-entry space has zero image
under the projection below contributes nothing and is skipped.

Each possible source gives a vector with twelve directed bits,
then their sum, then one bit per clear four-face. Pivot on the
highest occupied bit. The basis vectors supported in the low
twelve positions span exactly the combinations satisfying all
the extra equations, since the highest pivot in a nonempty
combination cannot cancel. Project a surviving vector $v$ to
$v+v^{\mathsf T}$ together with its upper-triangle sum. Check
whether the span contains zero in all symmetry positions and
one in the last position.

Omit `--all` for the shorter replay when the first weight is one.

| Elimination | Full replay | After middle-pair test |
|---|---:|---:|
| Initial twelve-entry test | 1,723 | — |
| One round | 656 | 17 |
| Two rounds | 3,136 | 27 |
| Three rounds | 10 | 0 |

No genuine candidate can be removed in any round. This contradicts
their necessary existence and proves the theorem.

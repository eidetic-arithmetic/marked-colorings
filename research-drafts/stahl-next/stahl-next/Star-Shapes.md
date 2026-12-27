# Checking fixed full-star configurations

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

The refined weighted bound holds for every four- or
five-tip set. The finite cases were replayed with CaDiCaL
2.1.2 and the independent ordered RUP checker. Five
tips with a constant coordinate are covered by the
[analytic proof](Star-Density.md#five-stars-in-a-common-slab).

| Tips | Constant coordinate | Shapes | RUP cases | Checked RUP inferences |
|---:|:---|---:|---:|---:|
| 4 | No | 11 | 11 | 2926494 |
| 4 | Yes | 35 | 65 | 7495008 |
| 5 | No | 57 | 57 | 1794075 |

The four-tip sets with a constant coordinate also give
six direct contradictions from the directional counts.

## The finite reduction

Use the [matching cube tests](Matching-Squares.md#an-exact-projection)
on the six-cube. Suppose the tip set $A$ has diameter
at most four, each tip has an unflagged full star, and
each opposite tip has an incident mark. Write $a=|A|$
and $e=e(A)$ for its number of internal edges. The
[generator](star_shapes.py) tests violations of
$$
                 m+\tfrac45 F\ge32+a+\tfrac14e.
$$

Translate one tip to zero, list all choices for the
other tips of weight at most four, and require every
two tips to have distance at most four. Take the
lexicographically first remaining set and remove all
its images under translations taking a tip to zero and
under coordinate permutations. There are 11 four-tip
sets without a constant coordinate, 35 with a constant
coordinate, and 57 five-tip sets without a constant
coordinate.

The constant coordinates can be sorted by their counts
of unflagged marks outside the stars. For the square
with a positive prescribed flag count, we instead put
one flag in one of three positions. Number the two
varying axes $0,1$. A flag on a varying axis can be
placed on axis zero, with its remaining varying bit
zero by translation and with just one or two constant
bits set by opposition and permutation. A flag on
a constant axis can be placed on axis two with its
two varying bits zero and just one other constant bit
set. The flag cannot have all constant bits zero because
it avoids the original stars and their opposites.

The tips use $6a-e$ distinct marks. Their opposites
need another $a-\nu(A)$, where $\nu(A)$ is the maximum
matching size in the induced graph of $A$. Take a maximum
matching among the marked edges joining opposite tips.
The unmatched tips require distinct marks beyond that
matching, since a mark joining two unmatched tips could
enlarge it.
These marks do not meet $A$, by the diameter bound.
They are all outside the flags, since opposition
would put the other mark of a flag at a tip. It follows
that $m\ge 7a-e-\nu(A)+2F$.

For a fixed tip set, choose a violation minimizing
$20m+16F$. An unflagged mark away from the tips and
their opposites is essential. Some square of nonzero
curl containing it has no other mark in its direction.
Otherwise we could remove just that mark. Similarly,
each physical edge belonging to a flag has an incident
square whose two transverse edges are both unmarked.
Otherwise flipping its edge bit would remove the flag,
keep the mark requirements in its own direction, and
preserve the transverse support on every affected square.
These give the two witness clauses in the generator.

Let $U$ be the number of unflagged marks outside the
original stars. Then $m=6a-e+2F+U$. A violation satisfies
$20m+16F\le639+20a+5e$. Counting $F$ jointly with $U$
imposes this inequality without conditioning on a
particular number of flags. The remaining clauses
use the original [local curl equations and row parity](Local-Curl.md#local-equations).

### Bounds from the five-cube slabs

The above count gives $F\le4$ except for four tips
forming a square. In that case $F\le5$. If five flags
were all on one axis $i$, a violation would have
$m=32$. The marks would consist exactly of the 20
star marks, ten flag marks and two opposite external
marks. The latter form a matching within the opposite
square, hence are in one of its two varying directions.

In the folded five-cube indexing axis $i$, the reduced
tips form a subspace $X$ after translation. The flag
set $R_i$ avoids $X$. In every transverse direction
constant on the original square, all its horizontal
marks are star marks. The [flag boundary test](Matching-Squares.md#the-boundary-of-the-opposite-pairs)
therefore gives no boundary edge of $R_i$ in those
directions with both endpoints outside $X$. Quotient
by $X$ and keep just these constant direction generators.
If $i$ is constant the quotient is the four-vertex
complete graph, with three vertices outside $X$.
If $i$ varies it is the folded four-cube $K_{4,4}$,
with seven vertices outside $X$. In either case the
quotient with the zero coset removed is connected.
Each component upstairs outside $X$ projects as a
cover, so has size divisible by three or seven,
respectively. The flag set is a union of those
components, contradicting its size five.

Thus the vertical flag orientations can be aligned
in every case. A projection with $k$
flags in a horizontal direction $j$ after removing
$i$ has $s_i\ge2k-t_j$ and $s_j\ge2k-t_i$, as in the
[one-star argument](Star-Flags.md#simplifying-the-possible-solutions).
The four other original axes supply at least $4a-e$
marks from the tips. Thus for these four- and five-tip
sets, a heavy projection would give
$$
                        m+F\ge28+4a-e,
$$
which is incompatible with a violation. Every projected
slab is light under these aligned orientations. It pays
at least twelve, or thirteen if it contains a full star.
Writing $n_i$ for the number of slabs containing an original
tip and $u_i$ for the unflagged marks in direction $i$,
the aligned price bound gives $u_i\le m-24-n_i$.
The generator subtracts the mandatory star marks on $i$
and adds this bound on the remaining unflagged marks.

For a tip set with a constant coordinate the generator
also uses the [folded star price](Star-Density.md#projecting-the-selected-direction)
in each projected slab. If some original tip edge
lies along $i$, its endpoints project to a common
full-star tip in both slabs. In this case we use
$u_i\le m-28$. To see this, any slab of price thirteen
has a flag at the common tip whose opposite edge was
already marked. Otherwise flip each flagged edge at
the tip and delete the repaired opposite edge. Each
flip preserves the transverse mark requirements because
the tip has every incident edge marked. Deletion only
removes a repair, so preserves the original square
requirements. The price is unchanged and the tip no
longer meets a flag, contradicting the
[unflagged full-star bound](Full-Star-Slabs.md#result).

The witness flag is shared with the other slab, since
both original lifts of the common tip edge are unflagged.
Its group has at least three original horizontal marks
and combined price two. It therefore contributes a
unit of price loss. If both slabs use the same witness
group, their opposite marks occupy different lifts and
the loss is two. Each slab thus pays at least fourteen
or accounts for a separate unit of loss in the bound
$m-u_i$ on the sum. The asserted inequality follows.

Every four-tip violation also has at least three marks
on each axis. Otherwise the four tips share two distinct
vertical edges, and there are exactly two marks on that
axis and no flags there. Their reduced positions have
distance at most three: one can choose the two original
tips in opposite slabs before dropping the direction.
Thus no new flag group without original flags is possible.
The repair cost is at most one per original flag. Since
both slabs have a full star, this gives $36\le m-2+F$.
But $m+F\le37$ under a four-tip violation, since $e\le4$
and $F\le5$.

### Replay

~~~sh
g++ -O3 -std=c++17 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B star_shapes.py 4 --checker /tmp/square_rup
~~~

The optional `--constant` selects sets with a constant
coordinate, and `--flags` checks a single total number
of flags. Positional argument `5` selects five tips.
For four tips with a constant coordinate, the recorded
replay uses this partition. The indices start at zero,
and `--stop` is exclusive.

| Shape indices | Flag counts |
|:---|:---|
| 0 | 0 through 5, separately |
| 7, 8, 11, 16 | 0 through 4, separately |
| 9, 10, 12, 17, 18 | 0 through 3, separately |
| 1 through 6, 13 through 15, 19 through 34 | All together for each shape |

## Three tips without a constant coordinate

There is one such set of diameter at most four, represented
by $(0,15,51)$. To see this directly, orient the axes so
that in each axis the majority of the three bits is zero.
The three tip supports partition the six coordinates. Since
each pair of tips is at distance at most four, each support
has size at least two. Thus all sizes are two and each two
tips are at distance four.

The refined bound holds for this set. At $F\le2$ use
the [two-star bound](Star-Groups.md#the-low-flag-cases-for-two-stars)
to require $m+4F/5\ge34$ and replay the three remaining
cases. At $F=0$ sort the counts of unflagged marks outside
the stars within each coordinate pair and then sort the
pair totals. Every pair permutation is realized by a cube
symmetry preserving the star set. Indeed the tips are
three points of the four-point even-parity plane on the
coordinate pairs, and a translation can bring the missing
fourth point back after permuting the pairs.

At $F=1,2$, take one flag and send its axis to zero by
these symmetries. Opposition lets us take coordinate one
of its reduced position to be zero. Swap the remaining
two coordinate pairs, and swap within each, to put their
populations in increasing order and their set bits first.
The two populations cannot be $(0,0)$ or $(0,2)$ because
the flag avoids every original star. The remaining four
positions are $16,20,52,60$.

| Flags | Checked RUP inferences |
|---:|---:|
| 0 | 206089 |
| 1 | 165285 |
| 2 | 377832 |

Use `3 --flags F` to replay one of these cases. The two
higher flag counts are excluded by the projection argument
below.

The stars and opposite witnesses give $m\ge21+2F$.
A violation therefore has $F\le4$ and $m+F\le35$.
The directional argument above would give $m+F\ge40$
if an aligned projection were heavy, so every aligned
projection is light. Each major slab has two stars
at distance four and the minor slab has one. By the
[slab bounds](Full-Star-Slabs.md#two-more-slab-patterns)
the two projected slabs need at least $21+18=39$ marks.

In every direction the three mandatory vertical positions
are distinct. Exactly one pair is at reduced distance four,
namely the majority pair, and the other two pairs have
distance three. If there are only three or four vertical
marks, there is no original vertical flag. With just the
mandatory positions there is at most one new flag group,
requiring at most two repairs, and each original transverse
flag requires at most one repair. This gives at most
$m-3+F+2\le34$ projected marks.

With one extra vertical position and no opposite pair,
there are at most three new groups. The extra position can
be at distance four from at most one majority tip, since
three vertices of a five-cube cannot be mutually at
distance four. This gives at most $m-4+F+6\le37$ marks.

With one extra position opposite a mandatory one, consider
the five groups incident to their folded vertex. Use zero
vertical bits or flip both vertical bits at this pair. In
groups without old flags, the flip interchanges active and
inactive groups. If $q$ of the $t\le5$ such groups are
active for zero bits, the repair count there is at most
$\min(2q,4(t-q))\le6$. Old flags cost at most $F$ repairs
throughout, and outside the five groups there is at most
one new group from the majority pair. Thus the projected
mark count is at most $m-4+F+6+2\le39$. Equality requires
all five groups eligible, with three active at zero bits,
and the extra position opposite to the minority tip: if
it were opposite to a majority tip, the majority-pair
group would already be among those five. The minor slab
then has 18 marks and at least four projected flags,
three at its full star. Its price is at most fourteen,
contradicting the [incident flag bound](Full-Star-Slabs.md#two-more-slab-patterns).
Consequently every original direction has at least five
marks.

If an axis has exactly five marks and one original flag,
its vertical list consists of the three mandatory positions
and the flagged opposite pair. On the five groups at that
pair, orienting it makes at most two new groups active.
Each costs at most three repairs, since some original
horizontal mark is required by a nonzero square there.
The single possible majority-pair group outside the five
costs at most two, and the original transverse flags cost
at most $F-1$. Thus the projected marks total at most
$m-5+6+2+F-1\le37$, impossible. An axis with one flag
therefore needs at least six marks. An axis with two or
more needs at least seven from the three mandatory marks
and its flags.

For $F=3$, an axis with three flags would need nine
marks, and the split counts $(2,1)$ and $(1,1,1)$ each
require at least 33 marks over all six axes. Yet a
violation needs $m\le32$. For $F=4$, an axis with at
least two flags forces $m\ge32$, and four axes with
one each force $m\ge34$. Yet a violation needs $m\le31$.
This excludes both high flag counts analytically.

The same directional bounds apply if other coordinates
are constant. They require a light projection along a
direction splitting three stars into a pair at distance
four and a singleton, with no vertical edge within the
three stars and with $m+F\le35$. In that direction there
are at least five marks and at least six if it has one flag.

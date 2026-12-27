# Three extra bits on a single matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Correcting all errors](Correct-All.md) · [Two-bit intermediates](Opposite-Intermediates.md) · [Full-layer descent](Johnson-Descent.md)

## The matching obstruction

Let a binary palette on a middle Johnson layer have Hamming distance
at most $2s+1$ on each exchange, for an integer $s\ge0$. On one
matching cube of dimension $n\ge1$ designate $2s$ labels per
direction, all lists disjoint. Compare each designation to either
orientation of its own bit. Use any list $F$ of additional labels.
Suppose the designations and $F$ are opposite at opposite cube
corners.

Assume on this cube

1. Across the two ends of an $i$-edge there is at most one error
   in the list for $i$ in total.
2. On a step where some moving designation fails to change, no
   nonmoving designation changes.

Then
$$
                            |F|\le 2.                            \tag{1}
$$
Two extras may change on a step. Only the two displayed conditions
need to be tested on the matching. The proof uses the Johnson
exchange bound away from the matching just to exclude a square
having both diagonals of length $4s+2$.

In particular, under the
[marked palette reduction](Johnson-Descent.md#a-necessary-obstruction-in-a-marked-saving),
a saving produces $2sn+2d+1$ labels with $d\ge1$. It forces a
violation of condition 1 or 2 on **every** complete matching,
for every assignment of the $2s$ designations per pair and their
signs. The same conclusion applies after a valid reduction to a
smaller middle layer.

We prove (1) by projecting to any three extra bits. We send paths
to the graph of the target three-cube and fill input squares with
small subsets of its six faces. The main point is that the faces
used on the boundary of an input three-cube cannot cover the
target boundary. This lets us work one dimension higher than a
lift to a tree.

## The paths and their tags

Suppose $F$ consists of three bits. Write $E(x)$ for the set of
directions in error and $x^A$ for flipping a set of directions.
Call a corner clear if its error set is empty. Use
$$
          P(x)=x^{E(x)},\qquad G(x)=F(P(x)).
$$
On a bad step (a missing moving change) the moving error toggles
and all other errors are unchanged. The extras can change in at
most two bits by the exchange bound. On a good step each end has
no moving error, and among nonmoving errors and extras together
at most one bit changes. Thus correcting any error removes just
that error. We can correct any subset in any order and $P(x)$
is clear.

On a bad step $P$ is constant. On a good step correct the errors
common to both ends. The new step is good and at most one error
remains. If present this error consumes the nonmoving change so
the two readings of $F$ agree before the last correction. In
particular each step of $G$ has length at most two in Hamming
distance.

Send each edge to a shortest target path between its $G$-readings.
For a **long** edge (distance two) the two clear points are
at input distance two, since after the common corrections one
error off the moving direction had to remain. Tag the edge
*mediated* if a clear intermediate exists between these points.
Use its $F$-reading as midpoint, necessarily one step from each
end. If both intermediates are clear they have the same reading,
since otherwise both full diagonals have distance $4s+2$, against
the [Johnson diagonal test](Complete-Fold.md#the-last-square).
Tag the edge *unmediated* otherwise and choose either midpoint,
consistently for each unordered pair of clear points and
equivariantly for complementation. This is possible since no
long pair has complementary readings in three bits.

These paths depend only on the unordered pair of clear points up
to reversal, and complement with the input. A long edge determines
one target square, its **plane**, the unique square containing
both its readings.

## Restrictions on a square

Take chains over $\mathbb F_2$. We claim the path sum around
each input square bounds a subset of at most two target squares,
subject to these restrictions.

* A nonempty filling requires a repeated $G$-reading among the
  four corners. Each target square used is the plane of a long
  side of the input square.
* Using two target squares requires all four sides long.
* If exactly three sides are long, the fourth is a stay. For a
  nonempty filling the plane used comes from an **unmediated**
  side incident to the stay, and the two other long sides are
  **mediated**.

Such a filling is unique since the only nonzero two-cycle on the
target boundary uses all six squares. Indeed inclusion of a square
in a cycle forces inclusion of each adjacent square. The filling
therefore respects complementation.

### Repeating an error set

If two or more steps are bad, they collapse under $P$, and any
two remaining paths joining the same clear points cancel. Suppose
there is just one bad step in direction $i$. Its end with error
at $i$ loses that error also on the incident good step, since
the opposite $i$-step is good. Both removals leave the same set
of errors, on opposite corners.

If all steps are good, the raw list of error bits and $F$ takes
steps of length at most one. It cannot alternate two changes
around the square. These changes would concern only labels off
the two moving lists, giving distance $4s+2$ on both diagonals
as in [the square argument](Correct-All.md#shifting-a-whole-square-by-one-common-set).
Thus two opposite corners agree on this list, or there are two
adjacent copies each of two adjacent list values.

For this last word with differing error sets, correct their
intersection throughout. One side becomes clear and the other
has an error at the same direction $k$ off the square. Along
both transverse steps the extras stay fixed. Thus the clear side
has constant $F$, since an extra change there would alternate
with the hidden error at $k$, again forbidden. The two final
corrections on the other side flip the same $k$, so that side
ends with equal or adjacent readings. Write $a$ for the constant
reading and $b,c$ for these final readings. The paths around
$a,a,b,c$ cancel or fill one plane of a long side. Indeed if
$b=c$ only the two paths from $a$ to $b$ matter. If $b,c$
are adjacent, their distances from $a$ differ by one and are
at most two, so the only possible cycle uses a long side and
the two single steps around its plane. This proves the restrictions
for this word.

In all remaining cases take opposite corners $x,z$ with
$E(x)=E(z)=A$ off both square directions. Write $X=P(x)$ and
$Z=P(z)$. Flip $A$ on all four corners. For an intermediate
corner $y$ write $Y=y^A$. There are three possibilities.

* If $E(y)=A$, then $Y=P(y)$.
* If $E(y)$ adds one direction to $A$, exactly that error
  remains at $Y$.
* If $E(y)$ omits one direction $l$ of $A$, then $Y=P(y)^l$.
  This point is clear or has one error. An error off $l$
  forces $F(Y)=G(y)$, by the good step from $P(y)$.

These exhaust the options by the one-step rules.

### Comparing the two intermediate routes

If $G(x)=G(z)$, each route via $G(y)$ cancels unless both its
steps are long and their midpoints differ. In that case it
bounds their one common plane. Adding the two fillings proves
all restrictions in this case.

Suppose $G(x)\ne G(z)$. For each intermediate $y$ consider first
a clear $Y$. Its reading is at distance at most one from $G(x)$,
$G(z)$ and $G(y)$. The path via $G(y)$ reduces to the path via
$F(Y)$. Indeed if $Y\ne P(y)$ we are in the omission case.
Then for either long side incident to $y$, the clear $Y$ is a
midpoint, so the side is mediated and uses that midpoint. For
a single step or stay inserting $F(Y)$ makes no difference as
a chain, since the Hamming graph has no triangles.

If $Y$ has an error outside the square directions both incident
steps are good and spend their extra slot on it, contradicting
$G(x)\ne G(z)$. An error on a square direction gives
$G(y)\in\{G(x),G(z)\}$. In the addition case correcting it
goes to $X$ or $Z$. In the omission case the error is off $l$,
so $G(y)=F(Y)$ and the good step to one neighbor forces this
same reading there. Thus this route has a stay and follows
one shortest path between $G(x),G(z)$.

Consequently both routes reduce to shortest paths of length at
most two. If they differ, $G(x),G(z)$ are at distance two
and we fill just their plane. At least one $Y$ is erroneous,
since two clear intermediates would use identical midpoints
by the diagonal test. So the used plane belongs to a long
side incident to a stay.

Finally suppose three sides are long and the filling is nonempty.
The fourth side is a stay by parity. The route with two long
steps necessarily has clear shifted intermediate $Y$, by the
preceding cases, and both its steps are mediated through $Y$.
For the other intermediate $w$, a clear $W=w^A$ would give the
same path after reduction. An addition to $A$ would make the
long edge join the actual clear pair $X,Z$ and likewise use
$Y$. Thus $w$ omitted $l\in A$, and $W$ has an error on a square
direction. The long edge joins $P(w)=W^l$ to one of $X,Z$,
say $X$. Both intermediates are erroneous, one being $W$ and
the other $X^l$, where the original error of $x$ at $l$ has
yet to be corrected. This proves the required unmediated tag
and finishes the square restrictions.

## No three-cube covers the six planes

Here is the finite combinatorial lemma we use. Label the vertices
of a three-cube by vertices of a second three-cube with adjacent
readings at distance at most two. Give each distance-two edge one
of two tags. Assign a set of target squares to each input square
subject to the three restrictions above. Then their union omits
at least one target square.

[The full verification](three_target.py) uses only Python 3.10+
and checks a relaxed assignment problem. Translate the reading
at vertex zero to zero by a target bit flip. Loop over the
$8^7$ remaining words and discard those with any distance-three
edge. Record the plane of each long edge and discard the word
unless all six planes occur. If a cover exists, assign each
plane to just one input square using it, deleting duplicate
uses. All restrictions survive such deletions.

For each input square with a repeated reading, list all nonempty
batches it may receive. Allow any single available plane or,
when all sides are long, any two. In the three-long case allow
only the plane of a side touching the stay, and record the
required tags on all three sides. (The three long sides form
a triangle of distinct readings after the stay is contracted.)
Choose one unassigned plane and try each remaining input square
and allowed batch containing that plane. Remove the square and
its whole batch, keeping consistent tag requirements on shared
edges. Empty batches never need to be selected. This recursion
tests every possible cover, since its next plane must have one
assigned input square. Running `python3 three_target.py` gives

```
All steps of length at most two 430003
All six planes present 7854
Covers 0
```

## The antipodal contradiction

The chosen chains on vertices, edges and squares respect boundaries
and commute with complementation $\tau$. On any input three-cube
the sum of the six fillings has zero boundary. By the finite lemma
it misses at least one target square, so is zero. Thus we may send
all three-cells to zero as well.

For completeness take an input vertex $c_0$, and cubical chains
$c_i$ with $\partial c_i=(1+\tau)c_{i-1}$ for $1\le i\le3$.
These exist by contractibility of the solid input cube, since
the first right side has even augmentation and the subsequent
ones are cycles. Write $D_i$ for their images in the target
boundary. Then $D_3=0$ and $(1+\tau)D_2=0$. On each dimension
of the target boundary the cells are paired freely by $\tau$,
so $D_2=(1+\tau)B_2$. It follows that
$D_1+\partial B_2$ is invariant, hence equals $(1+\tau)B_1$.
Now $D_0+\partial B_1$ is invariant too, impossible since
its augmentation is one. This proves (1).

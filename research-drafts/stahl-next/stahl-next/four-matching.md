# Four marked columns on one fixed matching

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $U$ consist of ten ordinary points and $X$ of four further
points with nonnegative integer weights $w_i$ totaling $W$.
Suppose the five-sets have palettes meeting demand $1+e(S)$
and disjoint sets use disjoint palettes. Fix a list $L$ leaving
at most $W+3$ other names. A trace is **active** if every name
of $L$ has a witness disjoint from the trace and $X$. As in
[the four-column theorem](four-columns.md#theorem), the witnesses
may use further points.

Pair the ten ordinary points and assume **each of the five pairs
is active**. On the five-cube of transversals, give opposite
vertices opposite signs. Some edge with differently signed ends
has an inactive trace of four common choices. Equivalently,
join neighboring vertices if the trace of their edge or its
opposite is inactive. Some component contains two opposite
vertices. Indeed otherwise assign constant signs on components
and opposite signs on opposite components.

In particular, in a saving to $5+W$ names at fourteen points
with four designated marks, the following two requirements on
a matching and two fixed names are incompatible.

* Every ordinary transversal can use one of the two names.
* For each matched pair the other eight points see both names.

Give vertices the signs of their chosen names. Complementary
transversals have different names and the opposite edge at a
sign change witnesses both names. This contradicts the theorem.

Thus when [looking for pairs in ordinary cores](four-cores.md#theorem),
a saving forbids a matching that suppresses every name except two
by matching a pair in each of their cores and still leaves both
other names visible on the complement of every matched pair. The suppressed names can
share a prescribed edge. Only the 32 transversals require the
two-name coloring.

## Which rows can be compared

Suppose every edge with differently signed ends, called a split
edge, has active trace $T_e$. Take the four columns
$P_i(e)$ of size $1+w_i$ from $T_e+i$. Use the
[opposite-row argument](four-columns.md#the-rows-and-their-repetitions).
The omitted pair is active by hypothesis. Thus in each column
the union of two opposite entries has size at most $w_i+2$.
The repeated names of a row have one of two forms.

* A single name occurs at least three times.
* Two names occur twice each, on disjoint pairs of columns.
  Call this a double row.

All other entries are unrepeated. Opposite rows have disjoint
sets of repeated names. Moreover the opposite of a double row
has just one repeated name, occurring four times. Indeed after
reserving the common entries, each in just one column, a double
row requires four changes and uses two of the at most three
names left for both rows.

Fix a three-dimensional cube face. Throughout it column $i$ uses
at most $w_i+2$ names among the split rows, by taking the two
opposite fixed choices as an active pair. They are contained in
the active trace of any opposite split edge.

Call two distinct split edges in the face comparable unless they
are parallel and differ in both other free coordinates. Thus each
edge has at most one incomparable partner. For comparable edges
$e,f$ there is an active triple avoiding $T_e\cup T_f$.

* For edges in one square use the three opposite fixed choices.
* For edges of different directions use the two opposite fixed
  choices of the face and the choice opposite to the one fixed by
  $f$ in the direction of $e$. The triple lies in $T_{-f}$.

Hence any two columns $i,j$ on these two rows together use at
most $w_i+w_j+2$ names, by the palette on the triple extended by
the other two marks. We have no such bound across the incomparable
pairs.

## Isolating a possible third name

If two columns of one row are disjoint, they exhaust the two-column
bound, so on a comparable row a new entry in one of these columns
has to come from the other.

At a double row with repeated names $a,b$, every repeated name
on a comparable row is therefore $a$ or $b$. A new entry must
come from the intersection of the two columns of the other pair.

At a row with one name $a$ repeated three times, among comparable
rows having just one repeated name there can be **at most one**
different repeated name. Indeed each such name must occur at
least twice in the original three columns on its new row.
It must come from the original fourth column, since it is new
in at least one of the three. So both occurrences are new.
The three columns allow only three new positions altogether.
At a fourfold repetition the same
conclusion holds. Two different new repeated names would each
require at least two new positions, exhausting all four. Each
was present once originally, and all new entries are these two
names. Consider a row repeating the first one. It has to lose at
least three copies of $a$, requiring at least three new entries
and so at least one new occurrence of the second name. The old
occurrence of the second name must then be lost as well. This
requires all four new entries on this row, repeating both names,
a contradiction.

Three single rows with distinct repeated names are therefore
impossible. Among any three, some row is comparable to both others.

Consequently if all rows are single there are at most two repeated
names. If some row $e$ is double with names $a,b$, only its
incomparable partner $f$ could use a repeated name outside
$\{a,b\}$. In this case every other split row is comparable
with both. There is at least one such row, since a square through
$e$ has another split edge. Each such row is single, as a double
one would force $f$ to use only $a,b$. They all have the same
repeated name $a_0\in\{a,b\}$. For double $f$ use the intersection
of the two pairs of names, and for single $f$ use the exclusion
of three distinct single repetitions just proved.

## Paths with a prescribed first step

Use the [product of two graphs](active-cube.md#eight-facets-against-nine-squares).
For the vertex attached to a split edge use
$(h(e),h(-e))$ where $h$ chooses the first repeated name in a
fixed order. Pair the split edges in each square. As in the
[no-exchange argument](four-columns.md#no-exchange-in-a-square),
the two endpoint pairs of a path cannot be reversals of one
another. Connect them by changing each differing coordinate
once, always keeping the coordinates distinct.

Impose one convention. **At a double row, move its coordinate
first when leaving that endpoint**, if the coordinate changes.
This is allowed since its neighbor in the square uses one of
the two repeated names, both absent from the opposite row.
There is no conflict of instructions. At one endpoint only one
factor can be double. If both endpoints are double in the same
factor, their pairs of repeated names agree and their choices
agree. Instructions at opposite ends for different factors
specify the same order of the two moves. Choose the paths at
opposite squares by swapping factors.

On the boundary of each three-face, sum the paths modulo two.
In each factor the cycle uses at most two names, after cancellation.
Indeed in the exceptional configuration of the preceding section
the double edge $e$ is paired twice, in its two incident squares
of this face. Both neighbors use $a_0$. If $h(e)\ne a_0$, the two
first steps are identical, keeping the opposite coordinate at
$h(-e)$, so cancel. The selected name at $e$ then contributes
nothing else to that factor. The only remaining possibilities are
$a_0$ and the name selected at $f$. The argument applies separately
to the opposite face for the other factor.

Each such cycle is zero or bounds one square in the product.
As in [eight facets against nine squares](active-cube.md#eight-facets-against-nine-squares),
the eight faces of each four-face therefore give a zero two-cycle.
The [antipodal parity contradiction](active-cube.md#the-parity-contradiction)
proves the theorem.

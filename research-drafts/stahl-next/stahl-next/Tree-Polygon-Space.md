# The topology of the calibrated polygon space

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Individual polygon contractions](Tree-Polygon-Contractions.md#the-individual-obstruction) ·
[The filling histories](Tree-Opening-Polygons.md#a-filling-by-two-moving-steps)

## Exact order under rotation

Let $b=2t+1\ge3$, $r\ge1$, $N=rb+2$ and $d=(N-r)/2$.
Use the indexed complex of
[chronological slides, triangles and squares](Tree-Polygon-Contractions.md#the-individual-obstruction).
In a split slot retain the order of its visits, including
on an open edge. Thus opposite chronological readings can
give different arcs even if both join the same two vertices.
Call this finite two-dimensional complex $L$.

**The indexed complex $L$ is simply connected. The quotient
by rotation has fundamental group $\mathbb Z/b$, and each
window polygon represents a generator.** In particular the
factor $b$ for the individual contractions is exact, including
in integral homology. Any additive score in any abelian group
vanishing around the filling cells takes the same value on all
the oriented window polygons.

In addition $L$ is homotopy equivalent to a wedge of
$b\chi-1$ two-spheres, where $\chi$ is the Euler characteristic
of its quotient, computed below.

## Reducing arbitrary loops to minimal slides

Use the large triangles
$0\le u\le v\le b$ from the
[once-around construction](Tree-Polygon-Contractions.md#moving-once-around-the-circle).
They start just after the separator omitting the repeated
point $q$, and have two mobile steps through $q$. The
boundaries consist of minimal slides. It remains to control
the intersections in their interiors.

Every vertex amounts to a list of $d$-sets $R_i$ in slot
order. At a boundary let $X$ be the intersection of its
two sets and let $Y$ be the complement of their union.
Then $|Y|=r+|X|$. Count an incidence with that boundary
for every point in $X\cup Y$. Every point has odd total
incidence, since it toggles an even number of times and
$b$ is odd.

At an interior vertex of a large triangle the two steps
have reached distinct separators different from the cut.
Across each such collision $|X|=1$. At the other separators
$X$ is empty. One can recover the repeated point $q$ from
the list. It is incident three times, once at each collision
and once at the cut. Every other point is incident once.
This follows directly by composing each exchange through
$q$ with a separator omitting neither endpoint. Hence the
cut itself is also determined.

At a collision where $q$ is not the common point, the
common point must be the other endpoint of the direct
step. Where $q$ is common, the other endpoint may be any
one of the $r+1$ points of $Y$. Indeed it is absent on both
sides of the collision, and choosing it removes it from the
omissions of the separator. Its roles can be interchanged
with those of any of the other $r$ absent points. They
have identical readings in the displayed list. These choices
at the two collisions are independent since only $q$ occurs
at both.

Consequently all large triangles representing a given
interior vertex are connected by single changes of those
choices. Two triangles related by such a change share a
whole path from that vertex to a minimal vertex. Keep the
changed collision at its separator and slide the other
step to the outer boundary or to the diagonal, with
the same chronological labels in both triangles. This is
the shared-side argument of
[the individual contraction](Tree-Polygon-Contractions.md#sharing-a-side-between-different-triangles).

The graph of minimal slides is connected. The once-around
paths connect all distinguished points at one base. Sliding
with a fixed configuration connects its successive bases.
The configurations are connected by exchanges with the
two free symbols, which retain the base at the changed
separator.

For each vertex of $L$ choose a path to this graph inside
some incident large triangle, constant if already minimal.
For any two choices in the same triangle, the path between
the two resulting minimal vertices through the given vertex
can be replaced up to homotopy by a path on the triangle
boundary. For choices in different triangles the shared
paths just proved give the same conclusion by a sequence
of replacements. Now take an edge loop in $L$. Treat
each edge inside one large triangle, joining each end to
the boundary in that triangle. The whole edge with these
joins can be moved to the boundary, and the changes of
joins at successive vertices can likewise be replaced by
paths of minimal slides. Thus every loop can be moved to
the minimal graph. Its contraction follows from the
[indexed result](Tree-Polygon-Contractions.md#integrating-over-the-omitted-sets).

## The cyclic covering

In a general cell count incidences also at a moving step,
using both endpoints. A point at a separator counts as
above, using the last and first visits of its neighboring
slots. Every point has odd incidence by the same toggle
count. The total is at most $rb+4=N+2$ since the two
direct steps each contribute two incidences, whether in a
slot or collapsed at a separator. On a minimal slide or
its ends the total is $N$. Some point has a unique incidence.
It marks one slot or one separator, precluding a nonidentity
rotation fixing the schedule.

Thus the quotient is covered freely by $L$, with deck
group cyclic of order $b$. Each window polygon advances
the indexing by $N\equiv2\pmod b$, a generator, by the
[successive rotations](Tree-Opening-Polygons.md#a-cycle-of-windows).
This gives the assertion about scores as well.

For $r=2$ the order remains exact even in the larger space
of all calibrated equal faces modulo time translation from
[the equal-face description](Tree-Opening-Polygons.md#the-equal-face-interpretation-when-two-points-are-omitted).
The $b$ runs still admit the cyclic indexing cover there.
Indeed a nontrivial return of the same schedule before
visiting all runs would repeat a complementary pair of
vertices. Such a repeat is impossible on a tree path by
[the subforest argument](Tree-Errors.md#the-law). Labeling
a run boundary varies locally continuously since all the
runs have length $1/b$. Thus the same shift gives a lower
bound of $b$ on the order, and the contracted $b$-fold
traversal already lies in this space.

## Counting the cells

Set $s=r+1$ and $T=rN!/(r!)^b$. In the rotation quotient
there are $T$ large triangles. At the cut choose its
distinguished omission $q$, order the two free endpoints,
and assign all remaining omissions. An open two-cell
determines those choices from its ordered steps and
separators. Thus the number of two-cells is
$$
                          F=T b(b+1)/2 .
$$
There are $T/r$ minimal slides by the
[history count](Tree-Opening-Polygons.md#omitted-points-and-direct-steps).
At each minimal vertex there are $s$ choices of outgoing
minimal slide, since the distinguished point and any one
of the $s$ absences at its exceptional separator can be
the direct pair. This gives $T/(rs)$ minimal vertices.

In the interior of a large triangle, when the first direct
step is fixed at an integer $i$, the common point at its
collision is $q$ exactly when $i$ is even. Indeed it enters
$q$ in the first slot and reverses at each intervening
separator. The second direct step has common point $q$
exactly at odd integers. Thus the multiplicities of the
two kinds of interior edges are
$$
                    a_i=s^{[i\text{ even}]},\qquad
                    c_i=s^{[i\text{ odd}]}.
$$
As for vertices, the repeated point and the cut are
recoverable on these edges. Their moving direct step is
retained in its actual chronological order. The multiplicity
at an interior vertex $i<j$ is $a_i c_j$ by independence.

Summing the reciprocal multiplicities gives the numbers of
edges and vertices in the quotient,
$$
\begin{aligned}
 E/T
  &= 1/r + \sum_{i=1}^{b-1} ((b-i)/a_i+i/c_i)
   = 1/r+2t(t+1)+2t^2/s,\\
 V/T
  &= 1/(rs)+\sum_{1\le i<j<b}1/(a_i c_j)\\
  &= 1/(rs)+t(t+1)/2+t(t-1)/s+t(t-1)/(2s^2).
\end{aligned}
$$
Then $\chi=V-E+F$. The simply connected finite complex
$L$ has free second homology of rank $b\chi-1$ and no
other reduced homology. The Hurewicz theorem represents
a basis by spheres. The resulting map from their wedge
is a homology equivalence of simply connected CW complexes,
hence a homotopy equivalence.

Run `leancap-run python3 -B tree_polygon_cells.py` to count
the chronological cells directly.

| $b$ | $r$ | $V$ | $E$ | $F$ | $\chi$ |
|---:|---:|---:|---:|---:|---:|
| 3 | 1 | 180 | 720 | 720 | 180 |
| 3 | 2 | 11,760 | 52,080 | 60,480 | 20,160 |
| 5 | 1 | 23,940 | 85,680 | 75,600 | 13,860 |

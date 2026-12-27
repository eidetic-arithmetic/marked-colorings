# Three highest visits in every polygon filling

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[The chronological complex](Tree-Polygon-Space.md#exact-order-under-rotation) ·
[Contracting a polygon](Tree-Polygon-Contractions.md#the-individual-obstruction) ·
[The window orders](Tree-Opening-Polygons.md#a-cycle-of-windows)

## A ranking theorem

Fix odd $b\ge3$, $r\ge1$, $N=rb+2$, $d=(N-r)/2$.
Give the $d$-sets of $N$ points **any strict total order**.
Use the $b$ slots of the
[two-step histories](Tree-Opening-Polygons.md#a-filling-by-two-moving-steps).
A separator joins disjoint sets and omits $r$ points. The
omissions partition all but two points $x,y$. The two direct
steps exchange $x,q$ and $q,y$ for one omitted point $q$.
In a square they split two different slots, giving $b+2$
chronological visits.

**Some square has all the following properties.**

* The two highest visits are in the two split slots, one in each.
* The third highest visit is in an unsplit slot.
* The three cyclic gaps between these slots are all odd.

In fact such a square occurs in **every** cellular filling
of the $b$-fold traversal of any window polygon in the
[indexed complex](Tree-Polygon-Space.md#exact-order-under-rotation).
Here it suffices to use an integral two-chain having the
specified boundary. One can start with any particular window
order, carrying the slot indices through all $b$ traversals.
Such fillings exist by the individual contraction.

For a coloring one may rank one color above the other. For
example, if a family of sets meets the labels of every vertex
of a chosen filling, ranking that family first gives the three
highest visits all in it. Indeed choose the lower alternative
of each split slot in the square. The resulting vertex must
still contain a family member.

## A complex test on the slots

Number the slots from $0$ to $b-1$. Use a unit $u$ modulo $b$
and $\zeta=\exp(2\pi i u/b)$. Replace the order by distinct
integer ranks $a(R)$ increasing with it. For $K>1$ take the
complex function
$$
       F_K=\sum_{j=0}^{b-1}\zeta^j
                    \sum_{R\text{ in slot }j} t_R K^{a(R)} ,
$$
where the durations $t_R$ in each slot sum to one. This
defines a compatible function, affine on each square and
triangle. Rotating the slot indices by one multiplies it by
$\zeta$ or $\zeta^{-1}$ according to convention.

The chronological labels in a two-step history are distinct.
Indeed outside $q$ each point has exactly one incidence,
counting omissions and direct endpoints. If a proper nonempty
cyclic interval of steps returns to the same label, the
number of incidences of each point in it has the parity
of the number of separators in it. One of this interval
and its complementary interval has an even number of
separators. That interval has no incidence outside $q$.
It cannot have a direct step, and at most one separator
can omit only $q$. The even interval is therefore empty,
a contradiction.

For large $K$, zeros are possible only inside squares.
Indeed if at most one slot is split, take the highest
singleton rank $A$ and divide by $K^A$. The singletons
then sum to a unit direction plus an error tending to
zero. A single varying slot contributes a nonnegative
multiple of a different direction. Since $b$ is odd and
$u$ a unit, no two directions are parallel. This excludes
zero, also on the edges and vertices. All estimates need
only hold on a finite list of cells.

In a square write $i,j$ for the two split slots and $k$ for
the slot of the highest singleton rank $A$. After division
by $K^A$ the singleton sum tends to $\zeta^k$. To get zero,
the two remaining nonnegative coefficients must tend to
the unique real solutions $v,w$ of
$$
                        v\zeta^i+w\zeta^j=-\zeta^k.
$$
Neither can be zero. Thus both must be positive and the
three directions surround the origin strictly. In each
split slot the two endpoint ranks must straddle $A$,
since otherwise its normalized contribution would tend to
zero or infinity. Conversely these conditions give a unique
interior zero for all sufficiently large $K$, of local
degree $+1$ or $-1$ by the two independent directions.

In particular these are precisely the squares with the
first two properties of the ranking theorem and with the
three indicated directions surrounding the origin. For
$u=(b+1)/2$ the latter condition is exactly the third
property. The determinant sign for a consecutive pair of
directions with cyclic gap $g$ is the sign of
$(-1)^g\sin(\pi g/b)$. To surround zero the three signs
must agree, and the gaps sum to an odd number.

## The charge on an individual filling

Follow one indexed traversal of a window polygon. The end
returns to the start up to rotation by $N\equiv2\pmod b$.
The angular change of $F_K$, in turns, therefore lies in
$\mathbb Z\pm 2u/b$ with the sign fixed by convention.
Each subsequent traversal gives the same change. The
winding on the indexed closed boundary of $b$ traversals
is consequently
$$
                            \pm 2u\pmod b .
$$
It is nonzero. Summing the winding on the boundaries of
the filling cells gives this same integer by cancellation
on edges. Only the squares just described contribute.
This proves the ranking theorem.

More generally for any unit $u$ the filling must use at
least $\min(c,b-c)$ such squares counted with absolute
multiplicity, where $1\le c<b$ is the residue of $2u$
and the three directions are tested at frequency $u$.
One can take $c=(b-1)/2$ since this is a unit modulo odd
$b$. These conclusions concern the two-step histories.
A transfer from their high-ranked labels to a monochromatic
geodesic remains open.

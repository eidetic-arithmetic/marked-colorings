# Coupling independent three-bit groups through one crossing

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The theorem

Consider a binary antipodal point cubic on the $m$-sets of
$2m$ points. On one matching suppose its color is a sum
on disjoint groups of directions. Allow a quadratic group
of arbitrary size. In each other group give the directions
nonzero labels $v_i\in\mathbb F_2^3$ spanning the three-space,
with color
$$
              [\textstyle\sum v_i x_i=s_*]+\sum_v q_v(x_v),   \tag{1}
$$
where $q_v$ is an arbitrary quadratic on the bits of label
$v$. Each group has its own labels and its own $s_*$. This
is the normal form for
[parallel quadratics](Parallel-Quadratics.md#a-three-bit-theorem),
moving zero labels and quadratic groups to the quadratic part.

Here is a test removing most multiplicity restrictions. Split
the quadratic for each label into its connected components
in the graph of quadratic terms, including isolated bits.
Each component has constant complement difference, by the
[normalization argument](Parallel-Quadratics.md#applying-the-walk).
Give each component as many steps as its size, all of its
label. When the difference is one, make one step charged.
All other steps are free. Write $C$ for the labels occurring
an odd number of times among the charged steps in this
group.

Count the groups of these two kinds.

1. **Seven labels.** $C$ consists of all seven labels and
   there are no free steps.
2. **Four labels.** $C$ is an affine plane missing zero.
   All free steps, if any, have one common label belonging
   to $C$, and their number is even.

**If the count is at most one, there is a one-change
geodesic to a complement.** The number of other groups
and all step multiplicities are unrestricted. The proof
also reduces any number of groups of the second kind, in
the absence of the first, to a checkerboard with specified
equalities between disjoint pairs of its initial bits.

## How to use a common crossing

In any group choose some actual directions as markers and
fix the other bits to values $u$ at the crossing. For
marker settings $x$ and $\bar x$, use the following
condition on the other bits. Starting at $(u,x)$ there is
a path flipping all nonmarkers exactly once, with cost
$k$ in color changes. We need this for only **one** of
$x,\bar x$ per diagonal. Indeed, reversing the path and
complementing it throughout the group gives the same cost
from $(u,\bar x)$. Every group has constant complement
difference by independence of its variables from the other
groups. Thus the terminal marker orientation chosen in
the crossing can be accepted in either order.

We shall use groups of three forms.

* With an ordinary path whose number of changes is the
  group's complement difference, put any unique change
  first by rotation and use that bit as marker. Both
  orientations admit a zero-cost suffix by the preceding
  argument. For zero changes take no markers.
* Some even groups will use two markers. They are
  checkerboard on their square and have a zero-cost suffix
  on both diagonals.
* At most one group will use one or two markers with a
  suffix of cost one on each diagonal.

The quadratic part supplies groups of the first form by
the [quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize).
Use a single crossing on **all** the markers together,
with all other bits held at the prescribed values $u$.
There is no cubic term on these directions since each
group contributes at most two. By the
[third difference test and matching theorem](Matching-Sections.md#the-theorem)
this block has a geodesic between some complementary
transversals with cost the complement difference there.
This difference equals one plus the sum of suffix costs
modulo two by antipodality and the suffix property. If
there is no marker, omit this crossing. Append the
independent suffixes from its terminal orientations.
With total suffix cost zero or one we get exactly one
change.

## Ordinary walks

In a group (1) use states $s=\sum_i v_i x_i+s_*$. A
step of label $v$ moves to $s+v$. A charged step costs
zero precisely when incident to zero, and a free step
costs zero precisely when avoiding zero. By the
[scheduling lemma](Parallel-Quadratics.md#a-general-reduction-for-interleaved-orders)
any ordered list of the prescribed types at any initial
state is realized with these costs. For suffixes after a
common crossing we will additionally specify the order
inside the components before the crossing.

Write $U$ for the set of labels with odd free multiplicity.
The xor of $C$ equals that of $U$, since the label sum
is zero by the normalization argument. Pair off equal
types and use first the steps of $C,U$. A walk visiting
zero and two distinct nonzero states can receive all
the paired steps by zero-cost excursions. With only
one nonzero state visited, a pair of another label can
first introduce a second nonzero state by spanning.

When $|C|$ is odd, the
[walk lemma](Three-Bit-Syndrome.md#closed-walks-on-eight-states)
gives an ordinary path with one change unless $C$ is all
seven and $U$ empty. If free steps are present in this
exception, take a pair of label 1 in suitable binary
coordinates. The following walk from zero costs one,
where underscores denote free steps.
$$
             2,\underline1,3,\quad4,\underline1,5,
                    \quad1,6,7 .
$$
Restore all other pairs. The remaining exception is
exactly kind 1 of the theorem.

When $C$ is empty, the free list $U$ has an order from
any nonzero state avoiding zero and returning to its
start, by the short check below. If any charged pair
is present, go out from zero on one of its steps, do
this walk, and return on the second. Restore the other
pairs as above. When there is no charged pair and $U$
is empty, start at a nonzero state different from some
available label and insert its free pair first to obtain
two nonzero states. When $U$ is nonempty two are visited
already.

For $C$ nonempty and even there is a zero-cost walk from
zero using $C,U$ except for the following four possibilities
up to a linear change of coordinates. We concatenate
digits to denote sets of binary vectors.
$$
     (1234,4),\qquad (123456,34),\qquad
     (123456,7),\qquad (2345,\varnothing).                  \tag{2}
$$
Here and above the small checks can be reproduced by
continuing the code of the walk lemma, which defines
`sets`, `labels`, `walk`, `reduce` and `xor`.

~~~python
from itertools import permutations

def total(S):
    return reduce(xor, S, 0)

for U in sets:
    if total(U) == 0:
        # walk() in the linked code checks for return to zero.
        # Use the same recursion with a translated final state.
        @lru_cache(None)
        def avoid(U, s):
            return not U or any(avoid(tuple(w for w in U if w != v),
                                       s ^ v) for v in U if v != s)
        assert all(avoid(U, s) for s in labels)

bad = {(C, U) for C in sets if C and len(C) % 2 == 0
       for U in sets if total(C + U) == 0 and not walk(C, U, 0, 0)}
listed = set()
for a, b, c in permutations(labels, 3):
    if a ^ b ^ c == 0:
        continue
    def image(S):
        return tuple(sorted((a if v & 1 else 0)
                            ^ (b if v & 2 else 0)
                            ^ (c if v & 4 else 0) for v in map(int, S)))
    for C, U in [('1234','4'), ('123456','34'),
                 ('123456','7'), ('2345','')]:
        listed.add((image(C), image(U)))
assert bad == listed
~~~

## Three simultaneous two-marker constructions

Use these markers and suffix orders in the first three
cases of (2). A digit with an underline denotes a free step.
The column $S$ lists the states immediately after the
crossing, with the orders in corresponding order.

| $C,U$ | Marker labels $A,B$ | $S$ | Suffixes |
|:---|:---|:---|:---|
| $1234,4$ | $1,4$ | $2,3$ | $23\underline4$, $32\underline4$ |
| $123456,34$ | $3,4$ | $1,2,5,6$ | $12\underline{3}\underline{4}56$, $21\underline{3}\underline{4}65$, $51\underline{3}\underline{4}62$, $61\underline{3}25\underline{4}$ |
| $123456,7$ | $1,6$ | $2,3,4,5$ | $23\underline{7}45$, $32\underline{7}54$, $42\underline{7}53$, $53\underline{7}42$ |

Choose a charged component of each marker label, prescribing
the actual first change there. In every component put its
charge first if it has one. Fix the initial bits with the
state outside the plane spanned by $A,B$, possible by
spanning and the arbitrary starting parity in each other
component. Both orientations of the marked bits are
available with all other initial bits fixed by
[reversing the component suffix](Parallel-Quadratics.md#choosing-the-time-and-the-starting-parity).
This gives a checkerboard on the two markers.

The states for opposite corners differ by $A+B$, so the
first row lists one representative per diagonal and the
other two rows give both options. Each displayed order
starts with a charged step to zero, and has cost zero.
At the first visit to zero insert every paired charge.
The free labels required in the displayed orders are
available at their indicated times. In fact in the first
two rows every such label is a marker label and in the
third it has no unpaired charge. Thus every charge of
that label has already been used.

The final state $E=S+A+B$ is nonzero. All the remaining
steps are paired and free. If two or more labels remain,
insert a pair of label different from $E$ there, and
insert the pairs of label $E$ in the middle of that
excursion. Other pairs fit at $E$. If there is just one
remaining label, in the last two rows choose the orientation
in each diagonal so that $E$ differs from this label.
In the first row, when this label is $E$, insert its
pairs just before the final free step. All charges have
already occurred there and the state is nonzero and
different from $E$. Thus each order accepts all pairs
with the charges first inside their components. For any
required reversal use the whole-group reversal of the
suffix, so the different groups impose no joint orientation
requirement. This proves the second form of group used
in the common crossing.

## The last plane and the single paid suffix

In the fourth case of (2), $C$ is an affine plane with
translation plane $P$ and $0\notin C$. If a free pair
has a label $v\in P$, partition $C$ into two pairs with
difference $v$. Each pair $a,b$ gives a zero-cost
excursion from zero on $a,\underline v,b$. If instead
there are two free pairs of different labels $v,w\in C$,
write $C=\{v,w,a,b\}$. Use the zero-cost excursions
$$
             v,\underline w,\underline v,w
        \qquad\text{and}\qquad
             a,\underline v,\underline w,b.
$$
All other pairs can be restored. The only possibility
left is kind 2 of the theorem.

For kind 2, take the four charged labels in any order
from zero. Exactly the middle two steps change color.
Insert the other pairs in this walk as before and apply
scheduling. Rotate the resulting ordinary path to put
a change first, reserving this actual bit as a marker.
Its suffix costs one from either orientation.

For kind 1, mark any two steps of distinct labels $A,B$
with the state outside their plane. All steps are charged
and the components are singletons. The marker square is
checkerboard. At any terminal state $S$ of the crossing
use the five charged labels in order
$$
                 S,\ A+B,\ S+A,\ S+B,\ S+A+B .
$$
This has just one change. Insert the remaining paired
charges at zero. This finishes the proof when there is
at most one exceptional group.

## The remaining equality problem

When there are several groups of kind 2 and none of
kind 1, each of them can instead contribute **two**
markers of distinct charged labels $A,B$. As before fix
the state outside their plane and put the charge first
in each component. The two other labels $c,d$ in $C$
are outside this plane and differ by $A+B$. One of
the two diagonals therefore gives terminal states $c,d$.
From $c$ use charges $c,d$, inserting all paired charges
at zero. Free pairs fit at the final state $d$ if different
from their common label. Otherwise start at $d$ and end
at $c$. Reversal of this suffix gives both orientations
on the chosen diagonal. Thus only a diagonal prescription
on each of these disjoint pairs is required. Rename bits
so that it is equality.

Consequently it suffices to solve the following checkerboard
problem. Markers of the first or second form above impose
no constraints. The odd number of markers left unrestricted
can be paired arbitrarily except one, imposing more
equalities. On $2b+1$ marker pairs the transversal colors
are checkerboard and each pair-count section is quadratic.
Find a one-change geodesic between complementary transversals
whose initial bits satisfy
$$
                     x_{2i-1}=x_{2i}\qquad(1\le i\le b).
$$
A solution here would dispose of all groups of kind 2
in the absence of kind 1.

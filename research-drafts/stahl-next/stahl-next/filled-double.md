# A double mark requires exactly one surplus point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
there is [at most one double mark](doubles-fifteen.md#result).
If it occurs there must be **exactly one surplus point**.
There are then six through eight small classes. The case of
two surpluses has [only unit marks](unit-surpluses.md#result).
Here we exclude no surplus.

Assign each maximal large class, of size above 726, at a point
of maximum degree. A point $v$ has weight $e_v$ and receives
$c_v$ assignments. With no surplus, $d_v=e_v-c_v\ge0$. Write
$D$ for the points of positive deficit $d_v$, with all other
points called full. Of the $6+W$ classes $j$ are small, with
$\sum d_v=j-6\ge1$ by [the ordinary cycle proof](paid-fifteen.md#result).
Use [the center distributions](low-fifteen.md#result). Run
`leancap-run python3 -B filled_double.py`.

Call small classes of size at least 672 medium. By [the size
theorem](wide-fifteen.md#theorem) they are of two kinds.

* For a triangle allow any vertex as center. The exceptions
  at it contain the opposite pair.
* Otherwise choose one fixed center. At most 55 members miss
  the center. A triple occurs in all of them up to one outlier
  at charge $1001-|F|\le304$, or two at charges 305 through 329.

## How many can use a deficit point?

An assignment of distinct medium classes paying all $d_v$ would
have to use three triangles. Indeed replace the assigned classes
and all large classes by stars. The other six classes need to
cover ordinary demand apart from the exceptions. Unless all
three assignments are triangles, the [forest schedule](five.md#a-general-cycle-lemma)
can hide all these exceptions on one cycle, contradicting
Schrijver's theorem.

To check this, `assignment` in [the code](filled_double.py)
uses [the large allowances](paid-fifteen.md#charging-the-lists)
under total charge 3003, paying 275 per small class. With six
marks one pair may pay any four Hilton–Milner exceptions since
they are five-sets of these marks by [repair](repair.md#one-exception).
Use one pair per assigned triangle and one triple plus one site
per other assignment. Allow a second site on the latter at an
extra cost of 30 each from the same budget.

Here and below the following single deletion limits how many
medium classes can use a point. Off $v$, each small class has
capacity at most [552](projection.md#theorem). Keep all large
classes with centers other than $v$. Each contributes at most
715 less its [fourteen-point charge](two-surpluses.md#charges-before-choosing-a-center).
Let $C_v$ total those charges and let $E_v$ bound the exceptions
of the classes at $v$ on the remaining fourteen. The room for
any decrease in small-class capacities is
$$
       B_v=552j-2002-715(j-6-d_v)-C_v+E_v .
$$
Indeed all remaining assigned units cost 715 each and cancel
the corresponding large-class star sizes. A medium nontriangle
with center $v$ costs at least $552-55=497$ of this room.
A triangle offering $v$ costs at least $552-\binom{12}3=332$.
Thus at most $\lfloor B_v/332\rfloor$ medium classes can offer
$v$ among their centers.

First use the minimum charges for the large classes and allow
one site per Hilton–Milner and eleven per other large class at
$v$. The following bounds are used for the number $u$ of medium
classes with **any** choice in $D$.

* For $j=7$ take $u=0$, by the cycle argument.
* For $j=8$ with just one deficit point take $u\le1$. If there
  are two, either at most one class can use them or one of the
  points is unavailable. Otherwise there is an assignment.
  Use the larger of one and the two single-deletion bounds.
* For $j=9$ take $u\le6$ as proved next.

### Six triangles meeting two deficit points

For $j=9$ the only row has a completely unassigned double and
one unassigned unit. The two single-deletion bounds are five
and three respectively. Every full point is available to at
most one medium class.

Suppose at least seven classes have a choice in $D$. There are
at least four choices of class for the double and at least two
for the unit. Any one of the seven can be used at a point it
offers in $D$, then the remaining two assignments made with
distinct classes. Consequently all seven must be triangles by
the cycle argument.

Delete both deficit points, an ordinary point and six such
triangles. There are no large classes at the three points.
Each surviving exception list contains an opposite pair of
full points, and these pairs are disjoint since full points
occur at most once. A matching of the remaining twelve can
take them all. This contradicts [ten losses on every matching](ten-losses.md#theorem)
since exactly three colors above the remaining weight are left.

## Pricing three classes with full choices

Take any three medium classes whose possible centers are all
full. Delete a center for each and pad with ordinary points
to reach three deletions. Delete those three classes and all
large classes assigned to deleted points. This again leaves
three colors above the remaining weight. Use the
[three-trace choice](triple-fifteen.md#deleting-up-to-three-medium-classes)
to select centers and at most three disjoint matching edges
hitting all the remaining traces. This uses the freedom to
choose any vertex of a triangle.

Suppose the large classes at a full point $v$ cost $a_v$ sites
and $q_v$ lists through four-sets. Give $v$ price
$$
                         w_v=a_v+5q_v .
$$
Ordinary points have price zero. With up to three matching edges
prescribed, uniform completion retains each individual site with
probability at most $4/5$. Indeed it needs at least two free
points after three edges, and the corresponding bounds for fewer
edges are smaller. Each retained four-set costs at most four
sites on a matching. Thus if the **sum of the three maximum
center prices plus the outliers is at most twelve**, the expected
loss is at most $48/5<10$, impossible. When centers repeat we
may count their large lists only once.

Here is the rank calculation in `full_centers`. Try all
[large charge and loss totals](two-surpluses.md#charges-before-choosing-a-center)
at every full mark. Update $B_v$ at these points by charging
the other full marks at their new fourteen-point allowances
and using $E_v=a_v+10q_v$. At deficit points keep the minimum
charges. Let $R$ be the remaining slack on fifteen after paying
the chosen costs, the minimum large charges at $D$, and $275j$.
If $l$ small classes are outside the medium range they need
at least $55l$ extra. There are at least $k=j-l-u$ medium
classes offering only full points. Their three cheapest maximum
prices have sum at most the sum of the three smallest among
the **$k$ largest** entries in
$$
    \{w_v\text{ repeated }\lfloor B_v/332\rfloor
       \text{ times per full mark }v\}\ \cup\ \{0\}^k .
$$
Indeed give each class a point realizing its maximum. Each
mark can appear at most the indicated number of times. For
these three classes count at most
$3+\min(3,\lfloor(R-55l)/30\rfloor)$ outliers. The checker
always has $k\ge3$.

| $j$ | Distributions | Cycle tests | Price tests passed | To refine |
|---:|---:|---:|---:|---:|
| 7 | 14 | 1604 | 737 | 33 |
| 8 | 10 | 180 | 122 | 0 |
| 9 | 1 | 3 | 1 | 0 |

## Three triangles or at most two

In the 33 comparisons needing refinement, all medium choices are
full since $j=7$. There are just four full marks, each of price
at most five.

**Three triangles suffice for a contradiction.** If a pair of
them share at least two points, delete two common vertices as
their centers. Neither leaves any exception. Choose a center
of the third and hit its opposite pair. With only one prescribed
edge, the [frequency bounds](ten-losses.md#ignoring-a-pair-or-triple)
give cost at most $8/21$ per site and $8/3$ per four-set, hence
at most $8/15$ per price unit. Even price fifteen is affordable.

Otherwise all pairwise intersections have size at most one.
For disjoint triangles at most one consists entirely of full
marks, so choose ordinary points when possible. With exactly one
intersecting pair choose the common point for both. With a point
common to all three choose it for all. In each case at most two
distinct full marks are used and the opposite pairs are disjoint.
For exactly two intersecting pairs choose the two intersections,
which kills the middle triangle and leaves disjoint pairs.
For three distinct intersections use all three as centers, one
per triangle in cyclic order. No exception survives and the
one-edge estimate again suffices.

With at most two triangles enumerate a price-maximizing point for
each, allowing any ordinary choice at zero. Deduct 332 per such
choice from the corresponding marked capacities $B_v$. Each
remaining occurrence of $v$ costs at least 497. Give each such
occurrence price $w_v+1$ to include its first outlier, and add
$k$ ordinary options of price one. Include the actual prices
chosen for the triangles. Take the three smallest among the $k$
largest as before and allow only the possible second outliers
in addition. All 690 comparisons give at most twelve. This
excludes no surplus.

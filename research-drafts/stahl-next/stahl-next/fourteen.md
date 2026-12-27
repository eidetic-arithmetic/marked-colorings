# All folds at fourteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On five-subsets of fourteen points demand $1+e(S)$ costs exactly
**$6+W$** intersecting classes for all nonnegative integer weights
of sum $W$. In particular
$$
                   \chi_{5q-4}(KG(14,5))=14q-8
                   \qquad(q\ge1).
$$
Together with [the other residues](five.md#theorems) this settles
every fold here. Complete the point weights to a common value
by adding stars to obtain the weighted assertion from the uniform
one. The standard coloring and full stars give the upper bounds.

Use the [first-failure reduction](five.md#normalization-and-capacities)
and the results at [twelve](twelve.md#theorem) and
[thirteen](thirteen.md#theorem). The
[unit-mark reduction](unit-fourteen.md#result) leaves five to eight
distinct marks, each of weight one. Take maximal classes. Assign
the large ones, of size above 550, at maximum-degree points. Their
centers are distinct marks by [the center bound](no-surplus.md#theorem).
Write $D$ for the marks left unassigned and call points outside
$D$ full. Of the $5+W$ classes, $j=5+|D|$ are not large, with
$6\le j\le8$.

Use the charge $L=715-|F|$ per class. The total is at most
$1573$. The $j$ classes cost at least 165 each. Call those costing
at most 198 medium. All others among the $j$ consume at least
34 more units. If $u$ large classes are Hilton–Milner and $r$
are not, the initial slack is
$$
             s=1573-165j-69u-103r.
$$
Run `python3 -B fourteen.py` after the checks in
[the unit-mark reduction](unit-fourteen.md#paying-all-unassigned-units).
The [code](fourteen.py) tries the actual lower charges in the
[table of large classes](link.md#keeping-the-number-of-exceptions-in-the-price-table)
before spending the balance on the medium classes.

## Two more trace bounds

For a class with a specified center, the exceptions are the
members missing it. Write $P_a,T_a,Q_a$ for a pair, triple or
quadruple contained in all but at most $a$ exceptions.
The trace can be used to hide its entire group by prescribing
one internal edge. Upon deletion of any point of the trace only
the $a$ possible extra sites remain.

A medium triangle has any of its three points as center with
$P_0$ on the opposite side. For any other medium class fix a
maximum-degree center. Use [the common triple theorem](wide-fourteen.md#theorem)
to get $T_2$ and at most 46 exceptions. For **charge at most 180**
one can always use $T_1$. Indeed for at least five exceptions this
follows from the bound at 184, for at most two it is automatic,
and for three and four the [greedy prefix test](thirteen.md#small-exception-lists)
visits 36 and 65 prefixes respectively.

At charge at most 212 allow the following alternatives, again by
the common triple theorem.

* Any of three centers with $P_1$ on the opposite side.
* A fixed center with $T_2$.
* A fixed center with at most eleven exceptions and $P_2$.
* A fixed center with $12\le g\le18$ exceptions and $P_0$.

In the last case **at charge at most 204 one also has $T_8$**.
Remove the common pair and the center. On the remaining eleven
points the $g$ triples forbid at most $204+g$ four-sets, by
counting four-sets disjoint from some triple. Each such four-set
is forbidden at the center. In a counterexample no point has
degree above $g-9$. Fix the first triple and successively choose
the triple forbidding the most new four-sets, retaining ties.
The marginal gains can only decrease. Drop candidates using a
point already at degree $g-9$. Stop if the remaining pool is too
small or if some point misses at most eight triples even counting
the whole pool. Points with identical incidences in the prefix
are interchangeable. For $g=12,\ldots,18$ the checker visits
$407,907,939,1027,1272,1274,1329$ prefixes and never reaches a
counterexample.

## Assignments and deletions

**An assignment of distinct medium classes to the points of $D$
is impossible, with the possible exception of three triangles.**
Replace them and the large classes by stars. The five remaining
classes must cover all ordinary sites except for losses in the
exception lists. The [linear forest schedule](five.md#a-general-cycle-lemma)
makes every exceptional site unstable in one cyclic order, so
Schrijver's theorem requires six colors.

Here are the inputs to the schedule. Use $P_0$ for a triangle,
$T_1$ otherwise up to charge 180 and $T_2$ above that, charging
at least 16 extra units for the latter. Use the same large-class
options as in [the earlier schedules](unit-fourteen.md#paying-all-unassigned-units).
For $u\ge3$ all Hilton–Milner exceptions come from one block
of six marks since $u>2(W-6)$ in the rows in question, by the
[block argument](few-units.md#six-point-blocks-of-unit-centers).
For $u=2$ the two five-sets share a pair since $W\le8$.

For $j=6$ also test either of the **two cheapest** of the six
classes. The second charge is at most $165+\lfloor238/5\rfloor=212$.
If one of the two is outside the medium range then at least five
are, spending at least 170 extra. In this case allow $P_2$ or
$T_2$ for the chosen class. The following counts include these
additional tests. The only omission is the three-triangle case.

| $j$ | Rows | Maximum $s$ | Cycle tests |
|---:|---:|---:|---:|
| 6 | 14 | 238 | 36688 |
| 7 | 10 | 142 | 5842 |
| 8 | 3 | 47 | 241 |

For a second obstruction, delete two points and the large classes
assigned there. Delete also **two further classes plus one per
deleted point of $D$**. The losses on every perfect matching of
the twelve remaining points must total at least six by
[the matching theorem](six-losses.md#theorem). Each large list
is [admissible](six-centers.md#a-matching-lemma), with at most
four sites or with $Q_1$ and distinct extensions of the quadruple.

Recall the [full-point obstructions](unit-fourteen.md#two-medium-classes-at-full-points).
At most two medium classes have only full choices, at most one
triangle and at most one other class. Two triangles are already
impossible if disjoint with a full choice in each, or if they
share a full point and one has a second full choice.

We need the following additional rules.

1. **A mixed pair at full points.** A triangle with a full choice
   and another medium class of type $T_2$ at a full point are
   impossible if among the large classes at most one list is
   longer than four, or all longer lists have $Q_0$. Delete the
   chosen centers, adding an ordinary point if equal. Prescribe
   $P_0,T_2$. With two short lists there are at most ten extra
   sites. With one longer list add $Q_1$ and there are at most
   seven. Both work by [the mixed bounds](no-surplus.md#mixed-prescriptions-on-twelve-points).
   With two long lists of type $Q_0$ hit just one quadruple in
   addition. The other has at most four retained extensions on
   any matching. Each of the two possible extra sites of $T_2$
   has retention probability strictly below one on this pool
   by the same mixed bound for seven sites. The expectation is
   strictly below six.

   The condition on longer lists holds whenever $j=8$, when
   $j=7$ with at most four medium classes or when $j=6$ with
   at most two. In each case with $r\ge2$ less than 48 extra
   units are left for the large classes. A list longer than
   four without a common quadruple costs at least $103+48$.

2. **Three nontriangles at one unassigned mark are impossible.**
   Delete that mark and an ordinary point. The three $T_2$
   prescriptions and six extra sites fit the mixed bound of seven.

3. **At most two medium classes can choose $b\in D$ if all their
   other choices are full.** For three including a triangle,
   delete $b$ and a full point of that triangle. This removes
   its entire list. There is at most one large list. Two $T_2$
   or $P_0,T_2$ work by the mixed bounds, using four sites or
   $Q_1$ for the large list. For two remaining triangles their
   opposite pairs are disjoint since a shared full point is
   impossible. Use [two prescribed edges](unit-fourteen.md#two-medium-classes-at-full-points).
   Three nontriangles were just excluded.

## One unassigned mark

Let $j=6$. Every medium class and both cheapest classes have only
full choices by the cycle tests. Thus there are at most two
medium classes. Two would be a mixed pair, excluded by rule 1.

Take the two cheapest. Delete their centers and the corresponding
large classes, adding an ordinary point if the centers coincide.
If one is medium, the five other classes spend at least 170
extra units. There are then at most four sites from deleted large
classes, or at most one $Q_1$ list and one single site. Indeed the
table gives either $r\le1$ or at most two exceptions per large
class. With neither medium, the six spend at least 204 extra.
Here $W=6$, $r\le1$ and each large list has at most two sites.
At most **two** sites from large classes survive in total, since
deleting a second marked point kills a Hilton–Milner exception
on the other five marks.

If one of the two classes has $T_2$, the other needs only $P_2$
or $T_2$. The mixed bounds suffice, with at most eight extra sites
or six with a quadruple. If one has three possible centers and
the other uses a pair, choose a center on that pair if possible.
Only the extra sites for the other class remain along with one
prescribed pair and the large lists. Otherwise prescribe the two
disjoint pairs. With at most four sites from large classes and
three further sites, the expectation is at most $7\cdot4/7<6$
by [uniform completion](fourteen-centers.md#four-large-classes-on-one-matching).
With a $Q_1$ list hit the quadruple as well, possible since an
unhit quadruple has at least two free points after fixing the two
edges. There are then at most five extra sites.

This leaves two fixed centers outside the medium range. If both
lists have at most eleven sites, use $11+11+2=24$ sites.
If just one does, prescribe the other's common pair and use
at most thirteen extra sites. Otherwise both have common pairs.
The cheaper costs at most $165+\lfloor238/6\rfloor=204$. Use
its $T_8$ and the other pair with at most $8+2=10$ extras.
All three cases are in the mixed table.

## Two unassigned marks

Let $j=7$. There are at least three medium classes. With at
least five, at most two have only full choices. With three or
four, rule 1 lowers this to one. If both unassigned points occur
among the choices, the absence of a distinct assignment means
just one class can use either point. This contradicts the counts.

Thus all choices in $D$ are at one point $b$. Rule 3 allows at
most two such classes, leaving exactly three medium classes, two
at $b$ and one with all choices full. Neither of the two at $b$
can be a triangle. Such a triangle would have two full choices,
giving rule 1 with a full nontriangle or the full-point obstruction
with a full triangle.

This last row has four Hilton–Milner classes and no other large
classes. Delete $b$ and a center of the full class, losing at most
one large site. If all three classes are nontriangles prescribe
three triples and use at most seven extra sites. For a full
triangle choose a center meeting one of the two prescribed triples
if possible. Then only one triple and one pair remain with at
most five extras. Otherwise the opposite pair misses both triples.
Two triples can always be hit simultaneously on the remaining
points, by a common edge or disjoint edges. Again at most five
extras remain.

## Three unassigned marks

Let $j=8$. There are at least seven medium classes. The large
classes have at most thirty exceptions altogether. In counting
the sites avoiding any chosen points of $D$, replace the large
classes by full stars and subtract their assigned marks. The
eight other classes must supply at least ordinary demand up to
these thirty losses.

We first check Hall's condition for assigning the three marks to
distinct medium classes. At most two classes have only full
choices. Two marks cannot have at most one class between them,
since among the other six or more classes at most two can use
the third mark by rule 3, and at most two have only full choices.

Suppose one mark is unavailable and put $S$ equal to the other two.
There are at most four nontriangles centered in $S$ by rule 2
and at most one at a full point. So at least two classes are
triangles and every triangle has a full choice. Rule 1 excludes a
full nontriangle. There is no all-full triangle either, as it
would be disjoint from a second triangle or share a full point
with it. At most two triangles meet $S$ just once. Indeed any
two of these must meet at that same point, with disjoint remaining
pairs, and rule 3 excludes three.

Count on the twelve points outside $S$. A triangle meeting $S$
twice contributes nothing. A triangle meeting $S$ once requires
the opposite pair. Each nontriangle centered in $S$ contributes
at most 46 sites. Allow one unrestricted class by Erdős–Ko–Rado.
Even adding the large losses gives only
$$
               330+4\cdot46+2\binom{10}3+30=784<792.
$$
This proves Hall's condition.

The assignment must use three triangles by the cycle checks.
Any nontriangle centered in $D$ could replace the triangle assigned
at its center. Thus all medium nontriangles have full centers.
On the eleven points outside $D$ only triangles with at least two
full choices contribute. If any such triangle occurs there is no
full nontriangle, and either there is just one all-full triangle
or there are at most two triangles with one point of $D$ each,
by the same pair and triple obstructions. If there is no such
triangle, at most one medium nontriangle contributes. Adding
one unrestricted class gives at most
$$
      210+\max\left(210,3\binom83+\binom82,2\binom93\right)+30
      =450<462 .
$$
This excludes the three-triangle case and proves the theorem.

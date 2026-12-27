# All folds on fifteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $n=15$ and arbitrary nonnegative integer point weights
$e_i$ of total $W$, covering the five-sets to demand
$1+e(S)$ by intersecting families costs **$7+W$**. In particular
$$
         \chi_{5q-4}(KG(15,5))=15q-8\qquad(q\ge1).
$$
Together with the [other residues](five.md#theorems) this gives
Stahl's formula at every fold.

It suffices to exclude a [minimum-mass first failure](heavy.md#theorem)
on fifteen points, since the formula holds
[through fourteen](fourteen.md#theorem). The uniform result gives
the marked version by completing every point weight to the maximum
with stars. For the upper bound use a seven-coloring and $W$ stars.

Use maximal classes and assign those of size above 726, called
large, to maximum-degree points. There are [only unit marks](unit-fifteen.md#result)
and [one surplus point](filled-units.md#result) $U$ with $1+e_U$
large classes. There are [eight or nine small classes](two-unpaid.md#result),
say $j$. Among $6+W$ classes the remaining $5+W-e_U-j$ large
ones pay one mark each. Thus **$j-5$ marks are unpaid**.
Write $D$ for these three or four points. Call the other points
full, including $U$.

We will either pay each point of $D$ once or remove two classes
at the same point. The reason these tests work together is that
a class with an imperfect triple of exceptions also has a
[shorter description](short-tails.md#theorem) that needs no triple.

## Deletion prices

Use the [budgets and center rooms](six-units.md#charges-and-descriptions)
from `six_units.charges` for $j=8,9$. The rows $L$ at $U$ (added
together) and $G_i$ at each other full mark give allowances
$(a,q)$ of individual five-sets and four-sets respectively. A
four-set represents any number of sites through it. Keep each
large class at its original center. We use the allowances on
restriction even if some of the losses have disappeared.

For each small class use the following descriptions, separately
on fifteen points and on fourteen off $U$. Entries are charges
above 275 or 163 respectively.

| Description | 15 | 14 | Room at each offered point |
|---|---:|---:|---:|
| Triangle with three offered centers | 0 | 0 | 245 |
| Fixed center, triple and at most one outlier | 0 | 0 | 365 |
| Fixed center, triple and at most two outliers | 30 | 18 | 365 |
| Undescribed | 55 | 36 | 0 |

Here a triangle offers its opposite pair as the trace of its
exceptions at each vertex. The bounds follow from
[the two restrictions](six-double.md#enumerating-the-choices).
All further deletions include $U$, so we can use either ground.

Delete $U$ and up to two more points. Pad with ordinary points
off $U$ to make three distinct deletions. If $k$ of the deleted
points are unpaid, remove **$2+k$ small classes** with centers
among the deleted points, together with all the large classes
assigned there. The latter number is one plus the deleted weight
minus $k$. Thus we have three names over the remaining weight on
twelve points. Every perfect matching must retain
[at least ten losses](ten-losses.md#theorem). Count the large
allowances at the deleted centers once, even if several small
classes used the same point. Add any outliers to $a$.

Use the following contradictions. A trace that disappears
requires no edge and may be dropped.

* With at most two traces, at most one a pair, use the
  [mixed matching table](mixed-lists.md#theorem). Also $a+6q\le17$
  suffices for any two traces admitting disjoint or equal edges
  by [uniform completion](six-double.md#pricing-the-exceptions).
* Three prescribed matching edges allow $a+5q\le12$.
  After prescribing them a five-set survives with probability
  at most $4/5$ and a four-set costs at most four retained
  extensions. This works for fewer edges too. Three triples
  always admit such edges. Use a common pair if there is one,
  otherwise Hall's theorem with two representatives per triple
  applies since the union of three has size at least six.
* With four or more edges prescribed in a matching,
  $a+4q\le9$ suffices without averaging.

### Two full choices

Any two descriptions offering full points give the test with
$k=0$. With at most one triangle try all full choices and
the two-trace tests above.

If two triangles share a full vertex and between them have a
second full vertex, delete both vertices, choosing the shared
one for the triangle that need not use the second. At most
one opposite pair survives. With at most four large lists,
the bounds for $a$ at $q=0,1,2,3,4$ are $16,13,10,7,4$.
These are within the one-pair row. Two triangles sharing two
unpaid points are also impossible if both offer full points.
Delete their full choices and hit the same opposite pair twice.

When no unpaid point is shared try any full choices with
$a+6q\le17$. Indeed unless the shared-vertex argument already
applies, any intersection is the unique full choice for both
and their opposite pairs are disjoint.

### Three classes at one unpaid point and a full point

If two classes offer $x\in D$ and a third offers a full $y$,
delete $U,x,y$, padding as needed. Use $k=1$. Drop any triangle
containing both $x,y$. If at most two traces remain, with at
most one pair, try $a+6q\le17$.

There is a second test for three triangles offering $x$.
Suppose at least two have no other unpaid vertex. Their
opposite pairs at $x$ and that of the third triangle are
pairwise disjoint. Indeed any two of the triangles include
one with two full choices, so a common vertex off $x$ would
be a shared full vertex already excluded. If **any** triangle
has an ordinary option or $U$, choose that as $y$. Only the
other two pairs remain and only $L$ is charged, with $a+6q\le17$.

## Refining the choices on fifteen

For the placements still possible on fifteen distinguish
the following types. The codes in the checker indicate
whether one can replace the triple by a short list.

| Code | Description | Alternative |
|---|---|---|
| `TRIANGLE` | Opposite pair | |
| `COMMON` | Common triple | |
| `FOUR` | Triple with one outlier | Four sites |
| `ONE` | Triple with one outlier | One four-set and one site |
| `FIVE` | Triple with two outliers | Five sites |
| `TWO` | Triple with two outliers | One four-set and two sites |

If a triple is common use the second row in the zero-extra-charge
group. Otherwise through charge 304 use the third or fourth
row, and at charges 305 through 329 use the fifth or sixth.
This is exactly the [short-list theorem](short-tails.md#theorem)
together with the [near-triple bound](wide-fifteen.md#theorem).
For one fixed choice of types we may use either description
in each test, independently.

### Assigning the unpaid marks

If a different class can be assigned to each unpaid point,
replace these classes and all large classes by stars and
delete $U$. Five classes must cover ordinary demand on fourteen
up to the exceptions. A cycle making every exception unstable
contradicts Schrijver's theorem. Try every assignment, charging
**all** large rows. Include the selected descriptions, adding
individual sites and four-sets to $a,q$ as appropriate.

Use the [linear forest schedule](five.md#a-general-cycle-lemma)
or, in the indicated cases, the following sufficient bounds.

| Further traces | Condition |
|---|---|
| None | $a+3q\le23$ |
| Pair | $16a+48q<264$ |
| Triple | $40a+128q<792$ |
| Pair and triple | $6a+16q<72$ |
| Two triples | $33a+98q<504$ |
| Three triples | $6a+14q<56$ |

The first three are [seven-pair tests](paired-fourteen.md#theorem)
and the next two use [two short traces](two-unpaid.md#a-cycle-hitting-two-short-traces).
For the last, prescribe up to three disjoint edges as above,
then complete uniformly to a perfect matching. After three
edges a surviving five-set still needs at least two specified
points among the last eight to avoid pairing together, with
probability $6/7$. With fewer prescribed edges the bound also
holds. The expected cost, one per retained site and two per
retained four-set, is at most $6a/7+2q<8$. Use the
[completion to a cycle](paired-fourteen.md#completing-a-perfect-matching).

### Two fixed centers at the same unpaid mark

Take two fixed classes at $x\in D$ and any one class with
only full choices. Delete $U,x$ and the full choice and use
$k=1$. Use the matching tests with at most three triples,
or at most a pair and one triple.

For a triangle beside two prescribed triples, require that
**every** full choice passes the pair and one triple test and
**some** full choice has $a+5q\le12$. If either triple meets
the triangle, delete the meeting vertex, killing that triple.
Otherwise choose the affordable vertex. Hit the two triples
away from the triangle and prescribe the opposite pair too.

### Four fixed classes

With two fixed classes at $x$ and two at $y$, distinct points
of $D$, delete $U,x,y$ and use $k=2$. Now the large price
is just $L$. If one or more triples can be replaced by short
lists, try all choices with at most three triples.

When $W=5$ and all four triples are common to their own lists,
we can hit **all four** by disjoint edges. In either group
at one center the triples are [equal or disjoint](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark).
Discard lost triples and repetitions. A pair common to two
triples can be taken immediately since these triples are
in different groups and the pair then avoids every other
triple. Otherwise any $r\le4$ triples have union of size at
least $3r-\lfloor r^2/4\rfloor\ge2r$, counting intersections
only across the two groups. Use Hall's theorem as in
[matching the ordinary points](four-cores-fifteen.md#matching-the-ordinary-points).
Require $a+4q\le9$.

## Replay

Run `leancap-run python3 -B short_tails.py` and
`leancap-run python3 -B unpaid_fifteen.py` after the
[seven-class check](two-unpaid.md#enumeration) and its inputs.

The [checker](unpaid_fifteen.py) keeps the $G_i$ and the points
of $D$ separate. The free position $-1$ represents any ordinary
point or $U$. It can repeat and we never infer equality from
two occurrences. When a full choice there kills a triangle
we use this only in the triangle making that choice. As in
[the two-unpaid enumeration](two-unpaid.md#enumeration) enumerate
multisets in nondecreasing extra cost, testing the rooms and
the two- and three-class deletions as each description is added.
When all remaining positions could be undescribed we can
ignore them. Every later test uses only a subset of the
described positions. Minimize the sorted multiset under
permutations of $D$, which has equal rooms throughout.

First require some placement on fourteen. Then try every
placement on fifteen and every refinement, sorting the codes
among identical descriptions. No agreements of centers or
traces between the grounds are required. For assignments the
set of selected class indices suffices, since the test uses
only the numbers of the various traces.

| $j$ | Budgets | Pass on fourteen | Placements on fifteen | Excluded by assignment | By a full choice | By four fixed classes |
|---:|---:|---:|---:|---:|---:|---:|
| 8 | 219 | 104 | 690 | 201237 | 1923 | 33 |
| 9 | 15 | 15 | 147 | 200240 | 12274 | 354 |

The last three columns count refinements, in order of first
exclusion. They exhaust the placements. Thus neither possible
value of $j$ can occur, proving the theorem.

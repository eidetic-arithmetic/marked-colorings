# Six marks without a marked Hilton–Milner center

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at sixteen with six unit marks,
**no maximal class is Hilton–Milner at a mark**. Nor can a marked
center have four common marked leaves, by the
[choice lemma](ordinary-paths.md#a-choice-at-six-marks).
Together with [seven units](Lower-Seven.md#theorem) and
[the five-mark exclusion of four leaves](three-omissions.md#no-four-transversal-pairs-at-a-unit-mark),
this rules out a marked HM class throughout the remaining range.
The [joint deletion argument](Distinct-Leaf-Centers.md#result) and
[three-pencil theorem](Three-Pencils.md#theorem) finish six units.

Assume there is such a class at $x$ in the set $B$ of six marks.
There are ten ordinary points $V$. As in
[the witness theorem](Fourteen-Columns.md#a-witness-outside-the-ordinary-restriction)
all six facets of $B$ have the same exact palette $L$ of six
names, including this class. It is the only marked HM class.
Every member of a class in $L$ uses at least two marks.
There are seven exterior names, those outside $L$.

## A diagonal bound on ten points

On **any four** one-mark columns $X+i$ with $X$ a four-set of $V$,
**any two** exterior names supply at least 72 incidences together.

Indeed five intersecting families of four-sets on ten points
leave total positive shortfall at least 18 against demand two.
Each has size at most 84 by Erdős–Ko–Rado, at most 75 without
a common point by Hilton–Milner. Two of the latter suffice as
$5\cdot84=2\binom{10}4$. Otherwise enlarge four families to
stars. Even these four alone have total excess above two at least
$4\cdot6+2=26$, counted at four distinct centers. Distinct
centers minimize this excess. Moving one copy of a repeated center
to an unused point cannot increase it, by pairing sets exchanged
by that transposition and using convexity of $(t-2)_+$.

Properly color the disjointness graph of the four-sets with the
four columns. Use the first of three specified points present,
with a fourth label in their absence. Permute the labels uniformly.
On the resulting diagonal $X+i(X)$ each exterior name projects
to an intersecting family, since disjoint rows receive different
labels. Thus the other five names leave at least 18 uses to the
chosen two on every diagonal. Taking expectations proves the bound.

After removing one or two ordinary centers and their assigned
large classes, use [the four-column estimate](Fourteen-Columns.md#the-bound)
on the remaining nine or eight ordinary points. The corresponding
bounds are at least $112-12=100$ and $140-24=116$, allowing
twelve exceptions per deletion. In these uses we delete exactly
one class per point.

## Which centers are available

Use [the unit notation and prices](Lower-Units.md#original-and-projected-bills).
Write $j$ for the number of small classes, $r$ for the surplus,
$o$ for the number of ordinary large assignments, and $t$ for
the number of exterior marked large assignments. All ordinary
large assignments are exterior. Otherwise the exceptions include
all six facets, contrary to the
[common triple for three or more](heavy.md#two-four-sets-suffice-above-triangle-size).
The ordinary centers are distinct. Deleting two classes at one
such point gives room $5\cdot1001-3003+24=2026$ at fifteen.
Even $270j+125(11-j)$ exceeds this for $j\ge5$.

Let $l=13-j-o-t$ be the number of large classes in $L$.
Every transversal pair in $B$ belongs to at most one class by
the witness theorem. Conversely a transversal pair of a class
in $L$ lies inside $B$, by maximality. For each $y\in B-x$
a witness $(B-\{x,y\})+v_y$ with $v_y\in V$ uses all five
names in $L$ other than the HM name, which misses it.
No other large class in $L$ can be centered at $x$, since the
five witness sites have at most one common point. A class at
$y\ne x$ has both $B-y$ and that witness among its exceptions.
If there are only two, they have four common points.
Otherwise there are at least three common points.

These other large classes in $L$ thus use edge-disjoint stars
of three or four transversal pairs on $B-x$, since the pairs
at $x$ are taken. Their centers are distinct, $l\le4$ and the
number $c$ of four-leaf stars is at most one. If $c=1$ then
$l\le3$, since on the four remaining vertices two three-edge
stars would overlap. The $l-1-c$ others have at least three
exceptions and pay the stronger three-exception price.

By the diagonal bound $t\le1$, omitting both proposed centers
and using at most twelve exceptions each. Let $e\le t$ count
exterior marked four-leaf assignments. Any such assignment must
be at $x$ by [moving the center](moving-hm.md#theorem). Hence
$$
                         o+e\le r\le o+t .
$$

On a projection deleting $i=0,1,2$ of the ordinary large centers,
call a small class eligible at sizes $854,672,517$ respectively.
Use [the three descriptions](Lower-Units.md#short-lists-in-the-selection-argument)
S, T and P. S and T have fixed centers. P is contained in a
triangle and can take any of its three vertices as center.

Among all remaining exterior large classes and eligible exterior
small classes at most one fixed center assignment can be marked.
Omit two proposed marked centers. S contributes at most thirteen.
T contributes at most $28+2$ since a triple with no marks has
at most $4(10-3)$ continuations and one with one mark at most
$\binom82$. With more marks there are none. Two such contributions
fall short even of 72. Also an exterior P triangle contains at
most one mark. Indeed a pair of marks in it must be transversal
in the original class. At $i=0$ this follows by maximality.
At $i=1,2$ an original member disjoint from that pair forbids
at least $\binom{16-i-7}3=56,35$ members of the projected
triangle, whereas at most $726-672=54$ or $550-517=33$ are
missing. A transversal marked pair forces membership in $L$.

Consequently if $u$ small classes fail eligibility on this projection
there are at least $6-o-u$ exterior small candidates with **fixed
ordinary center or flexible triangle containing at most one mark**.
Indeed of seven exterior classes, $o$ are ordinary large, at most
one is lost to a marked assignment, and at most $u$ to size.

## Selection with only one possible debt per triangle

Use the [payment rule](trace-audit/Trace-Audit.tex), Sections 5–6.
The ordinary projection points are surplus centers, so they are
already included in the final deletion. We need $q=4-r$ new
excesses. Select $q$ classes plus one more for each unpaid mark
used as center, requiring at least two assignments at each such
mark. This costs at most $q$ new points. Delete the centers,
pad with ordinary points, and take the surplus and all reservations
at deleted points as usual. It suffices that disjoint edges hit
the live prescriptions together, by
[the short-list argument](Lower-Units.md#short-lists-in-the-selection-argument).
A fixed S can be given a dummy triple with no subsequent obligation.
Ignoring the actual ordinary fixed centers in the hit test is safe.
Adding them only destroys prescriptions.

* For $q=1$ one candidate suffices, choosing an ordinary center.
* For $q=2$ three suffice. Two fixed choices work. With one fixed
  and one triangle choose an ordinary vertex of the triangle.
  Its opposite pair and a surviving fixed triple can be hit
  together, using a common edge if the pair lies in the triple.
  For two triangles with intersection of size two, center each
  at its private vertex, leaving identical pairs. For intersection
  of size three use two distinct paid points. For a singleton paid
  intersection use that point twice. Disjoint triangles work
  immediately. Thus if every pair fails, all three triangles meet
  pairwise just in the same unpaid point, since each has at most
  one mark. Center all three there and pay one debt.
* For $q=3$ three fixed choices work by the three-triple lemma.
  **Five candidates always suffice.** The finite check below shows
  that any unsuccessful four must have either two flexible rows
  or four flexible rows, in the latter case with intersection graph
  two disjoint edges. If all four-subsets of five failed, the
  flexible count could not vary by one. Thus all five are flexible.
  No graph on five vertices induces two disjoint edges on every
  four, since a vertex cannot have degree one after every deletion
  of another vertex.

For the finite check use the 93 multisets of four triples up to
isomorphism from [the selection checker](trace-audit/selection.py).
The prefix generation uses no pruning at this length. Mark each
nonempty subset flexible, and place unpaid labels on every subset
of the union of flexible rows meeting each such row at most once.
Other debts cannot be used. Give each fixed center the formal paid
label. In `trycase` the third argument is 1 to request three
excesses. The fourth gives the actual debts. Enumerate selected
subsets, orientations, exact payments and disjoint hits. Of
17,042 cases just two fail, one of each stated kind. Fixed-only
rows need no check.

## All profiles

Run `python3 -B lower16_six_block.py`. The [replay](lower16_six_block.py)
starts with all nonnegative [unit profiles](lower16_unit_profiles.py)
with one marked HM and no repetition. Enumerate $a\le o\le r$
where $a$ counts ordinary HM classes, and $t,c,e$ as above.
Split the $o-a$ others in every way between four leaves and
the other large row. Delete ordinary centers in order HM, four
leaves, other, taking every prefix of length $i$.

Use the [charge table](Lower-Five.md#charging-subsets-of-the-three-centers)
on the retained classes, including the stronger row already specified
inside $L$. Room $R_i$ is $(7-i)\binom{15-i}4-\binom{16-i}5$
plus the losses from the prefix minus these charges. Allow
$1,11,12$ losses respectively. **Eleven** holds since the fifth
point off four fixed leaves must avoid the original center.
Test the [required additional costs](Lower-Units.md#original-and-projected-bills)
on each prefix. The following maxima are before those additional
costs. In particular all survivors have $o\le2$.

| $j$ | $r$ | $o$ | Profiles | Max $R_o$ | Guaranteed candidates |
|---:|---:|---:|---:|---:|---:|
|8|2|1|3|135|3|
|9|1|0|1|158|5|
|9|1|1|4|64|4|
|9|2|1|7|100|4|
|9|2|2|4|11|4|
|9|3|2|4|11|4|

At zero deletions use $u\le1+\lfloor(R_0-137)/83\rfloor$
since one class has size at most 799. At one or two use
$u\le\lfloor R_o/60\rfloor$ or $\lfloor R_o/42\rfloor$.
Only the third row needs attention. With no failure it gives
five candidates. With one failure at least 60 is spent, leaving
at most four. All other small classes therefore retain at least
$731-4=727$ members, exceeding the triangle size 726.
All candidates are fixed. This supplies the three required
choices and proves the theorem.

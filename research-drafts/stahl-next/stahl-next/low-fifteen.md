# At most two surplus points at fifteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Result

In a [minimum-mass first failure](heavy.md#theorem) at fifteen,
at most three points are doubly marked. The other weights are
zero or one by [the triple-mark exclusion](triple-fifteen.md#result).
Assign each large class, of size above 726, to a maximum-degree
point. **At most two points receive more than their weight and
each has just one extra class.** Here are the counts of remaining
distributions by number $s$ of surplus points, distinguishing
Hilton–Milner classes among the assignments.

| Doubles | Support | $s=0$ | $s=1$ | $s=2$ |
|---:|---:|---:|---:|---:|
| 0 | 5–12 | 67 | 356 | 927 |
| 1 | 5–10 | 37 | 204 | 459 |
| 2 | 5–6 | 0 | 4 | 16 |
| 3 | 5–6 | 0 | 2 | 11 |

Run `python3 -B losses_eleven.py` and `leancap-run python3 -B low_fifteen.py`
after the matching tests in [the triple-mark proof](triple-fifteen.md#result).

## Preliminary deletions

Use [the center count](surplus-fifteen.md#original-charges) with
maximum weight one or two in `rows` of [surplus_fifteen.py](surplus_fifteen.py).
Its estimates use only the upper bound three on a weight,
support at least five and mass at most sixteen. Here are details
on ordinary padding. We have $j\ge2$ small classes and the mass
is at most fourteen. Indeed mass at least fifteen costs at least
$21\cdot125+150j$ so $j=2$ and at most one large class is outside
Hilton–Milner. This fails the 70-loss test there. Thus an ordinary
point exists.

No two positive surpluses can reach three in total and no single
one can reach three, by [the charge after two deletions](surplus-fifteen.md#charging-a-deleted-set).
For a lone point with surplus at least three, pad with an ordinary
point. If there were only one ordinary point at mass fourteen,
all fourteen marks would be units. The three-center bound on
all points would give $j\ge4$, costing at least
$20\cdot125+4\cdot150>3003$. Thus even a lone ordinary surplus
can be padded. The positive surpluses on points of weight zero
or one sum to at most two, using [the three-center bound](fifteen-weights.md#three-centers)
if there are at least three of them.

The preliminary tests give 2859 initial distributions with unit
marks only. Charges on fourteen and thirteen exclude 1176 and
333. With at least one double there are 5583 initial distributions.
The charges on fourteen, thirteen and twelve exclude 3382, 1137
and 187. [The three-deletion tests](surplus-fifteen.md#three-deletions)
exclude a further 49 by six lists, 63 by matching frequencies and
11 by the ordinary square bound.

## Four deletions and seven lists

Now the only distributions with at least three surplus points
are 21 with a double mark. For 15 of these there are at least
four surplus points. Delete four and their large classes,
leaving two colors above the remaining mass on eleven points.
For the exceptions of the removed classes use the
[allowances at fifteen](surplus-fifteen.md#three-deletions),
spending up to the entire original slack above minimum charges.
Each four-set now costs at most seven sites. For each distribution
some choice of four points costs at most 84 in every comparison.
This contradicts [the eleven-point bound](losses-eleven.md#theorem).

In the other six distributions the three surplus points carry
seven large classes. Delete these points and classes. On the
remaining twelve points [ten losses are required](ten-losses.md#theorem)
on every matching. If one list has at most four entries or all
its entries contain a common four-set, it costs at most four
on any matching. Choose one retaining at most five from the
[six other lists](six-centers.md#a-matching-lemma), impossible.

Thus all seven lists have at least five entries and no common
four-set. Each costs at least 255 and uses a four-set with one
outlier. This exceeds the budget in five cases. The last case
has $j=3$, with two further large classes costing at least 180
each and 33 units to spare. All weights are paid away from the
three points. Replace all large classes by stars and apply
[the ordinary square bound](square-cover.md#theorem) on the
remaining twelve. The seven lists cost at most $7\cdot5$ in
the bound counting four per four-set. The other two cost at
most six together since at most one charge can reach 200 and
neither can reach 215. The total must be at least 42, a
contradiction.

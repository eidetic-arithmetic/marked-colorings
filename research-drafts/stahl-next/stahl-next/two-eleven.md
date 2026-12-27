# Exact loss at eleven points with all marks

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On eleven points give every four-set $S$ demand $1+e(S)$ for
arbitrary nonnegative integral point weights of sum $W$. With $4+W$
intersecting families the minimum total deficit is **27**. Equivalently
at fold $4q-3$ with extra point weights of sum $w$, the price
$11q-6+w$ survives 26 incidence losses, and 27 can save a name.
Use $q-1$ extra units at each point for this specialization.

For the upper bound add a star per unit to the
[unmarked construction](eleven.md#theorem). Suppose a strict improvement
is possible with $W$ least. After the [unmarked theorem](eleven.md#theorem),
[one-mark theorem](one-eleven.md#theorem) and [mass
reduction](signed-eleven.md#proposition), only $W=2$ is possible.
No color can be contained in a star, since a full star can be removed
by consuming a mark or restricting to [ten points](marked-ten.md#theorem).
Enlarge to maximal intersecting families.

## Which centers are possible?

Call a size-101 family a Hilton–Milner class. It consists of the
sets through a center $z$ meeting a fixed four-set $E$ outside $z$,
and $E$ itself. Every other class has size at most 92 by the
[large-family list](eleven.md#all-large-nonstars). By the
[one-exception bound](high-eleven.md#proposition), there are at most
three Hilton–Milner classes.

Their centers fit under the marks, with multiplicities. To see this,
suppose $e_z+1$ of them have the same center. Drop these classes and
restrict away from $z$. The remaining $3+(2-e_z)$ classes incur at
most $26+(e_z+1)$ losses. The [restriction
lemma](nonstar-ten.md#restriction-while-preserving-diversity) permits
completion to nonstars. For $e_z=0,1$ this contradicts the respective
bounds 28 and 29 of the [nonstar theorem](nonstar-ten.md#theorem).
For $e_z=2$, two of the three exceptional four-sets meet since there
are only ten points outside $z$. Their classes share the transversal
pair consisting of $z$ and a common point. Erase one mark without
increasing any loss by the [reversed layer
rule](layers.md#erasing-a-mark-without-increasing-any-loss). This
contradicts the one-mark theorem.

## Keeping two different bounds after removal

Let $h\in\{0,1,2\}$ be the number of Hilton–Milner classes. Replace
all $h$ by stars and remove these stars and the corresponding marks.
The $6-h$ remaining classes satisfy two tests.

* Their sizes sum to at least $544-101h$ since initially we need
  $330+2\cdot120-26=544$ memberships.
* With the remaining $2-h$ marks their loss is at most $26+h$.
  The only possible increase per replacement is one at $E$.

For $h=0,1$ use the [one-mark selection rule](one-eleven.md#selection-and-two-stopping-rules)
with this new loss budget. Maximize the number of sites still needing
service that the next class covers. Break ties by maximizing that
number off the remaining marked points. Choose until one class is
left. The smallest guaranteed gain for any chosen class is respectively
$$
 \left\lceil(544-4\cdot92)/2\right\rceil=88,\qquad
 \left\lceil(450-27-3\cdot92)/2\right\rceil=74 .
$$
These last-step bounds also hold earlier since the size cap is 92.
At each prefix even filling the remaining positions at the first
class's size must permit the required total size. The first class
had maximum size because every site needed service initially.

Use the [placement bounds](one-eleven.md#bounds-during-placement)
for single points, pairs, earlier gains and available positions.
Fix each marked point in the target. No test here requires the
current prefix to have essential members outside every star. For
$h=1$ the optional star relaxation for the penultimate class uses
budget $27+t$ for $t$ exceptions. With two colors left a nine-set
with more than $96+26+h$ occupied sites is impossible. For one color,
charge all demand beyond the first at each site before testing vertex
cover. All these tests allow arbitrary last classes.

| $h$ | Remaining weights | Prefixes after each choice through two colors left | Last-color tests |
|---|---|---|---|
| 0 | 2 | 9, 288, 96,745, 1,688,550 | 0 |
| 0 | 1, 1 | 27, 3,963, 1,397,634, 9,847,068 | 0 |
| 1 | 1 | 13, 8,002, 1,581,147 | 2,171 |

All last-color tests fail. The counts of prefixes with two colors
left omit respectively 0, 11,452 and 10,693 discarded on nine points.

## Restoring two exceptions

Here the sum of four sizes is at least 342 and the unmarked union has
size at least 302. Choose a largest class $A$ of size $a\ge86$.
Next choose $B$ maximizing $g=|B\setminus A|$ among the rest.
With $b=|B|$ we need
$$
  g\ge\lceil(302-a)/3\rceil\ge70,\qquad b\le a,\qquad 3a+b\ge342 .
$$
Use the [placement and two-color tests](eleven.md#placing-two-families)
with budget 28. Just six pairs out of 10,345 pass after 42,014,811
two-color recursion calls.

Let $R$ be the complement of $A\cup B$. Of the two remaining
classes choose a larger one $C$, of size $c$. Then
$$
 2c\ge342-a-b\ge158,\qquad
 |R|-28-\min(c,g)\le |C\cap R|\le g .
$$
Indeed the last class has size at most $c$ and contributes at most
$g$ on $R$ by the choice of $B$. For placement of $C$ preserve
$R$ and $A\cap B$, which together determine the entire multiplicity
function of the prefix. The 17,578 placements yield just 14
prefixes admitting an arbitrary last color at budget 28.

The last test uses that a Hilton–Milner class substituted for a
mark makes one site cheaper but **twenty sites dearer**. For the
three fixed classes let $P_i$ be the sites covered at most $i$
times. A restoration at $(z,E)$ adds one unit of demand on the
omitted part $H$ of the star, the sets through $z$ disjoint from
$E$. It supplies one at $E$. Try all $11\binom{10}4=2310$ choices.
Before the payment at $E$ the two demand layers are
$$
 P_0\cup(P_1\cap H),\qquad P_0\cap H .
$$
Require that an arbitrary last color can finish within 27 losses
and that the necessary service is at most $c$. Either restoration
by itself must pass since undoing the other can cost at most one.

There are nine passing single restorations across the prefixes.
Within each prefix try all unordered pairs of passing choices,
allowing repetitions. For their holes $H,H'$ put $U=H\cup H'$ and
$V=H\cap H'$. The three layers before paying both exceptions are
$$
 P_0\cup(P_1\cap U)\cup(P_2\cap V),\qquad
 (P_0\cap U)\cup(P_1\cap V),\qquad P_0\cap V.
$$
Now pay the two exceptions in succession, clipping at zero. This
order retains even a charge from one class at the other's exception.
Every one of the 24 pairs fails the last-color test at budget 26.
This excludes $h=2$ and proves the theorem.

## Replay

Run `leancap-run bash replay27.sh` and then `leancap-run bash replay11.sh`.
The latter runs the [ten-point boundary check](nonstar-ten.md#replay),
the [zero- and one-removal search](one_eleven.cpp) with argument
`two`, and the [two-removal search](restore_eleven.cpp). The
[common placement code](eleven_types.hpp) reads the same 293 types
as in the unmarked proof. Both last-color tests use
[eleven_demand.hpp](eleven_demand.hpp).

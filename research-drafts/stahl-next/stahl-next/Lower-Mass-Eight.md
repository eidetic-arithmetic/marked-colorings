# Excluding mass eight at sixteen

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at sixteen, **$5\le W\le7$**.
This excludes both eight units and a double with six units.
The key is to price one choice of repairs at rank four on the
original ground, after using the projections to limit the number
of small classes.

## A general five-class obstruction

Take maximal classes and call a class small at size at most 936.
If exactly five classes are small, write $t$ for the number of
large classes with at least three exceptions off their assigned
centers. Then
$$
 \#\{F:|F|\le799\}\ge2\quad\text{or}\quad t\ge4.
$$
Indeed there is [at least one](Lower-Spread.md#theorem) such $F$.
If unique, retain all transversal four-sets in each color and
assign one additional color to each deficient four-set. Prefer
five extensions, then avoid this $F$ using the
[two choices](Lower-Options.md#assigning-the-repairs) when only
four extensions are available. The selected records still meet
the entire rank-four demand. To make the records intersecting
within each color costs at least
[126 deletions](Lower-Extension.md#theorem) in total.

In $F$ the [permutation argument](Lower-Nine.md#permutation-bound)
costs at most 70. Each other small class costs at most
[thirteen](Lower-Eight-Hundred.md#theorem). A large class costs
at most [one](Lower-Extension.md#all-colors-together), and costs
zero with at most two exceptions. Indeed a four-set missing the
center then has at most three extensions. These are simultaneous
upper bounds since we may intersect any approximating family
with the selected records. Thus $126\le70+4\cdot13+t$.

## The last budget

Suppose $W=8$. Use [Sections 4–10 of the trace audit](trace-audit/Trace-Audit.tex)
with [its checks](trace-audit/README.md). The selection theorem
on each projection and the charge table force $j=5$ small classes,
at most three distinct marked Hilton–Milner centers and at most
one further HM copy in all. In particular there are at most four
HM classes among the ten large ones. No assertion that the same
classes fail on different projections is required.

On sixteen points the total charge $\sum_F(1365-|F|)$ is at most
$7\cdot1365-4368=5187$. Each HM costs 209, each other large
class at least 292, increasing to at least 319 with three or
more exceptions by the [seven rows](Lower-Five.md#charging-subsets-of-the-three-centers).
Thus the room beyond the five basic small charges is at most
$$
 5187-4\cdot209-6\cdot292-5\cdot429=454.
$$
At least four small classes have size at most 839 by the
[840 test](Lower-Paid.md#when-five-classes-are-small) on the
original ground. One has size at most 799. These cost at least
$4\cdot97+40=428$ beyond the basic charges, leaving **26**.
A second class of size at most 799 costs another 40, and even
one large class with three exceptions costs another 27. Both
are impossible. This contradicts the five-class obstruction.

The bound on the remaining masses follows from the
[earlier weight reduction](Lower-Five.md#theorem). The last
budget and the five-class obstruction need no new enumeration.

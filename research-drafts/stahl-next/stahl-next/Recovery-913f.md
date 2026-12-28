# Recovering the repaired size-five proof at 913f93849

**Jason Gray and Nick Etz**

Reconstruction, replay and writing assisted by OpenAI models.

[Proof](Stahl-Five.md#theorem) · [Two corrections](Fifteen-Repairs.md)
· [Audit](Rank-Five-Audit.md#verdict) · [Supplement](Rank-Five-Supplement.md)
· [Subsequent marked results](Stahl-Unrestricted-Handoff.md#the-crown-jewels)

## What is established

On $n\ge10$ points, with nonnegative integral marks of total $W$,
the exact price of $5q-r+e(S)$ at every five-set, $q\ge1$,
$0\le r<5$, is $qn-2r+W$. The proof is computer-assisted.
The [scope and protocol](Rank-Five-Audit.md#scope-and-protocol)
and the [supplementary commands](Rank-Five-Supplement.md#run-the-supplement)
describe the dependencies. There is no full formalization.

### Where minimality enters

[Two-name descent](Rank-Five-Audit.md#what-descends) reaches
$5q-4$ with a palette of $qn-9$. At a list missing both deleted
names, drop the first remaining name of the list. At a list
losing both, take the first unused name. A neighbor of such
an insertion held neither deleted name, so it loses the inserted
name if necessary. Use one fixed order everywhere.

Complete marked instances to a uniform fold with full point
stars. Take the first failure by **order, then fold parameter**.
With $a_i$ full stars at $i$ the remaining marks are
$w_i=q-1-a_i$. A negative value would allow restriction to
smaller order. A positive star count everywhere would allow
a smaller fold parameter. Removing the stars leaves $n-9+\sum w_i$
names for demands $1+w(S)$. Minimize the residual mass under
the cap $q-1$. The remaining classes may all be saturated
nonstars. Smaller orders are available at every fold because
of the initial order comparison.

The [arithmetic and upper bounds](Rank-Five-Audit.md#order-of-the-upper-bounds)
and the [small-order reductions](Rank-Five-Supplement.md#first-failures-through-fifteen)
restrict the first failure to orders 16 through 25.

### Why the order-fifteen repairs matter

1. At a marked center with charge at most 281, a common triple
   is available only with **at least four exceptions** in the
   bound being applied. The maximal class with three exceptions
   $01234,01235,01678$ and 718 members through 14 has charge 280
   and only two common points among its exceptions. In the
   short case count pairs directly. At most
   $3+3(23)+7(7)=121$ of 126 complementary pairs are met,
   insufficient. The remaining case admits the triple argument
   and gives $78+46<126$.
   [Proof](Fifteen-Repairs.md#short-lists-at-a-marked-center)
2. At nine small classes, when no class offers the unassigned
   mark $v$, first delete the other two. Of six prescriptions
   on thirteen points at least four are pairs avoiding $v$.
   Deleting $v$ would require **all six** while the matching
   argument supplies five. Protect $v$ from deletion and allow
   it in a matching. In the last collision with triples
   $vp_1q_1,vp_2q_2$, delete $p_1$ and match $vp_2,q_1q_2$
   and a path edge. [Proof](Fifteen-Repairs.md#keeping-the-unavailable-point)

### Why the last projections come from one palette

At 16, use the [three-saving rank-four loss of 126](Multiple-Loss.md#theorem)
with exterior cap 111. This leaves at least 15 deficient four-sets
without the five-extension choice. Under the five unit marks at
most five such sets lie wholly in the marked support, leaving an
unmarked first column. The [ordered lift](Five-Lift-Parity.md#theorem)
uses a single comparison system. The
[orientation test](Comparison-Orientations.md#the-simultaneous-test)
keeps the comparisons across the different projections.

At 17 through 25 take one deficient four-set $X$. Exactly $w(X)$
families disappear on restriction off $X$. For each survivor,
$y$ is common to its restricted members if and only if $X+y$
belonged to that same family. The reverse construction works
because $X+y$ then meets every member and maximality applies.
The simultaneous rows must supply at least $1+w_y$ incidences at
each retained point. A retained prescription remains even when
a later restriction empties that family. The empty family serves
no sites. See [the projection](Rank-Five-Audit.md#what-the-incidence-projection-keeps)
and [the joins](Rank-Five-Audit.md#the-joins-to-the-last-fifteen-profiles).

The fresh frontier calculation gave 1,114 budgets, the stages
193, 175, 98 and the 27 disjoint keys in classes
$3+7+2+10+2+2+1$. In 10,000 four-unit placements, 9,750
permit just the short projections among the tested choices,
240 permit both and **ten need the singleton**. There are 47
one-site shapes, two coincident, leaving $5(47-2)=225$ refutations.
These are part of the certificate count below.

## Fresh replay on 28 December 2026

The pre-existing mathematical sources, programs and manifest in
this folder were unchanged from `913f93849` at the replay. The
two repairs were already incorporated. The runs used Python
3.12.14 with assertions, NumPy 2.3.5, `python-sat==1.9.dev27`
and g++ 14.2 in the shared queue.

| Job | New result |
| --- | --- |
| [Original](replay-rank-five.sh), [bridges](replay-rank-five-bridges.sh), [supplement](replay-rank-five-supplement.sh) | All $7+3+4$ groups completed with exit status zero. Arithmetic reproduced `five.txt`. The ten-loss search reached 606,828,866 nodes, 195,879 sums and 126,042,743 allocations. The final two lift witnesses checked 4,925 and 118,688 additions. |
| [Repair check](fifteen_repairs.py) | Maximal family 721, charge 280, two common points. The protected matching counts were 205,205, 1,430 and 5, totaling 206,640. |
| [Frontier](rank_five_frontier.py), [comparisons](comparison_orientations.py) | The joins above and all $15+312+3045=3372$ comparison instances. |
| [Archived RUP](rank-five-audit/archived-rup.py) | 27 instances, 1,311,231 inputs and 224,228 additions. |
| [Fresh RUP](rank-five-audit/replay-rup.py) | 1,041 instances, 186,240,668 inputs and 6,797,317 additions. There were 3,279 activation tests in 148 instances and one root conflict in the input. The 11-field output matched the entire [manifest](rank-five-audit/fingerprints.tsv) byte for byte. |
| [Checker tests](rank-five-audit/test-rup.py) | The fixtures passed. The independent full-scan propagation agreed on 250 random traces. The checker rejected 201 appended invalid additions. |

The manifest SHA-256 was
`a85cd3e1eebc09ccb019cdc9295036e87f4221eccaaa95f9898c19ee2e0a5e99`.
The exact comparison command is in the
[audit](Rank-Five-Audit.md#fingerprints-of-the-checked-inputs).
The separate propagation checker verifies the inputs that the
original generators produce. The reductions, including the two
written repairs, justify which inputs must be checked.

The unrestricted target remains the exclusion of a single
palette of $W+h+1$ names with demands $1+e(S)$ on $2k+h$
points. The size-five reductions give no fixed numerical bound
on the order or the mark mass in higher rank. The [current guide](README.md)
tracks the new results in that direction.

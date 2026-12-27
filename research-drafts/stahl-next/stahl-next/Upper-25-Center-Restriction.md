# Restricting to nonpositive center counts

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Setting

Use the [opposite-prescription setting](Upper-25-Overlap.md#result).
After dropping singleton cores, let the remaining ground have order
$l$ and weight $a$. Write $T$ for the nonsingleton prescriptions and
$z$ for the number of ordinary names. We use the
[cap on prescriptions](Upper-25-Overlap.md#result) and the
[previous budget and stable-cycle tests](Upper-25-Quartic-Budget.md#replay).

As before, enlarge the $z$ ordinary restrictions to nonstars. Use
the same five size categories, from Hilton–Milner through classes
of at most triangle size. For a possible set of category counts,
assign colors in the first four categories to centers. In the last
of those four use a point of maximum degree. Each assigned family
lies in a star at its center apart from its billed exceptions. The
bills are one site for Hilton–Milner, two for short four-leaf, at
most $l-5$ for long four-leaf, and at most $l-4$ otherwise. Long
four-leaf lists share a four-set. Above triangle size at $l\ge14$,
the last billed lists have at most four sites or consist of extensions
of a four-set and at most one other site.
[Exception bounds](Upper-25-Quartic-Budget.md#reserving-four-names)

## Counts on the full ground

Assign some prefix of $m$ colors to their centers and replace those
families by full stars, accounting for their exceptions separately.
At each point put $x_y=c_y-e_y$, where $c_y$ counts these stars.
Write $U=\{y:x_y\le0\}$, $n=|U|$, $p=l-n$, $u=-x(U)$ and
$P=m-a+u=x(Y\setminus U)$, using $Y$ for the current ground.
The other colors together with the exceptions must supply at least
$(1-x(S))_+$ on each five-set $S$.

For sets with exactly $j$ points outside $U$, the sum of $1-x(S)$
before taking positive parts is
$$
 \binom pj u\binom{n-1}{4-j}
   +\left(\binom pj-P\binom{p-1}{j-1}\right)\binom n{5-j}.
$$
This counts the occurrences of each positive and nonpositive entry
in the layer. Take the positive part of each layer sum. At $j=0$
its exact value is $\binom n5+u\binom{n-1}4$. Reject the summary if
the resulting lower bound exceeds the prescribed capacities, the
unassigned ordinary capacities and the individual exception bills.
An out-of-range binomial coefficient is zero.

## Counts on the restricted ground

On $U$ itself the residual demand sums to $\binom n5+u\binom{n-1}4$.
Every deleted point belonged to a prescription by the incidence
condition. Each prescription has at most four points, so at least
$\lceil p/4\rceil$ prescriptions no longer serve any site. Charge the
survivors as the corresponding number of smallest original sizes.
An unassigned ordinary color costs at most the lesser of its original
category cap and the restriction bound on $n$ points. This bound is
$H_n$ for $n\ge11$ by [nonstar completion](retained-five.md#a-restriction-bound-in-every-rank),
126 for $n=10$ by complementary pairing, and $\binom n5$ below ten.
Charge only the surviving extensions for exceptions through a
four-set. This costs at most $n-4$ if the four-set is retained and
zero otherwise.

For $n=10,11,12$ we can also discard more prescribed colors to leave
at most $n-9+u$ names. Charge their whole surviving lists to the
exceptions, choosing the largest cores first. A cover that short
needs at least $126,85,44$ lost incidences in the three orders,
respectively. The first bound counts complementary pairs and the
others are the [eleven-point](losses-eleven.md#theorem) and
[twelve-point](Matching-44.md#theorem) bounds.

## Compatibility between prefixes

At the empty prefix $(n,u)=(l,a)$. Adding a center at $x_y<0$
decreases $u$ by one. Adding it at $x_y=0$ decreases $n$ by one.
Adding it at $x_y>0$ changes neither number. Thus each new summary
must be reachable from a previously feasible summary by one of
these operations. At each prefix also require $p\le P$ and
$u\le2n$. If $p=0$, require $P=0$. These checks impose necessary
conditions and allow artificial summaries, which is harmless for
exclusion. Order the assignments by decreasing category capacity
minus its exception bill. Any order gives a necessary sequence of
summaries, since the selected centers come from a single fixed
cover. A type-count row is impossible if some prefix has no
summary. A numerical profile is excluded only if every admissible
type-count row is impossible.

Run `leancap-run python3 -B upper25_center_restriction.py`. The
[checker](upper25_center_restriction.py) prints the 175 survivors
from the 193 initial numerical profiles covered by these tests.

| Residual weight | Initial profiles | Surviving profiles |
|---:|---:|---:|
| 2 | 16 | 16 |
| 3 | 50 | 50 |
| 4 | 84 | 76 |
| 5 | 38 | 31 |
| 6 | 5 | 2 |

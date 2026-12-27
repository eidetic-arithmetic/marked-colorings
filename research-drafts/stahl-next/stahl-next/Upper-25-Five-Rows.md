# Four units and five rows on fifteen points

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In the [opposite restriction after singleton deletion](Upper-25-Adaptive.md#theorem),
there is no case with $l=15$, $a=4$ and $t=5$. Thus $t=a+1$
can occur only at $l=16$ with five prescribed four-sets.

## Buying one more assignment

The remaining lists are $34444,44444$, both with $z=9$.
Reserve four four-sets. Choose four of the nine unprescribed
names, assigning each to a center. It will suffice to show two
things about their exceptions.

* On **every** twelve points some perfect matching retains
  at most nine entries among the exceptions and the extensions
  of the four reservations together.
* On the original fifteen points we can make all exceptions
  of **any three** of those names unstable on a cycle, together
  with any four of the five prescriptions.

Indeed [ten losses](ten-losses.md#theorem) and the
[signed count bound](Upper-25-Adaptive.md#which-payments-are-forced)
give $b=5$, $u=5+8-12=1$, $f=0$ since the unreserved row
has size at least three. Thus at least three of the chosen
names can pay units at their centers. Pay the fourth unit
by an incident prescription. On the stable sites of the cycle
from the second assertion the other six names must meet
ordinary demand one. This contradicts Schrijver.

Here are the choices. In the order of the
[six categories](Upper-25-Adaptive.md#six-size-categories) the
size bounds are $876,821,801,766,746,726$. The six digits give
their multiplicities, including the small names in the last
position. The slack is the sum of these bounds and the sizes
of the prescribed lists, less the required $3003+4\cdot1001$
incidences. These are all counts surviving the earlier
[adaptive test](Upper-25-Adaptive.md#replay).

| Rows | Counts | Slack | Chosen names |
|---|---|---:|---|
| 34444 | 101403 | 22 | HFFF |
| 34444 | 103005 | 12 | HQQQ |
| 34444 | 110304 | 2 | HJFF |
| 34444 | 110403 | 42 | HJFF |
| 34444 | 201006 | 12 | HHQM |
| 34444 | 210006 | 32 | HHJM |
| 34444 | 300006 | 87 | HHHM |
| 44444 | 102303 | 2 | HFFF |
| 44444 | 202005 | 32 | HHQM |
| 44444 | 300006 | 32 | HHHM |

$H,J,Q$ are the first three categories, costing one site,
two sites or a block through a four-set respectively. $F$
is from the fourth category with all its exceptions through a
triple. It costs at most four individual sites on twelve
points. Each member of this category lacking a common triple
costs at least $766-731=35$ of slack by the
[exception table](link.md#keeping-the-number-of-exceptions-in-the-price-table).
Thus all the indicated $F$ choices exist.

$M$ is a small name of size at least 697. In every line
using it, the slack is less than 30 times the number of small
names, so one exists. By the [exception triple theorem](wide-fifteen.md#theorem)
its bill is a triple and at most one individual site, or it
lies in a triangle. In the latter case choose any vertex of
that triangle as center and bill the opposite pair.

## The two checks

For HFFF and HJFF the four reserved four-sets are accompanied
by at most thirteen sites. For HQQQ hit five of the seven
four-sets by [one matching](six-centers.md#arbitrary-sites-beside-four-or-five-quadruples).
Each other four-set retains at most four extensions, since
a retained four-set leaves only two matched pairs unused.
This gives $2\cdot4+1=9$. For HHQM there are five four-sets
with a pair and two sites, or a triple and three sites.
For HHJM and HHHM there are four four-sets with a pair and
at most four sites, or a triple and at most five sites.
The [mixed matching table](mixed-lists.md#theorem) gives the
claim in each case. A defining set absent from the twelve
points contributes nothing.

For the cycle, bound the remaining prescriptions by $3444$.
Write $(h,q,d,p)$ for counts of five-sets, four-sets, triples
and pairs to hit. Each selected name other than $M$ can be
charged two five-sets or one triple, using any triple inside a
four-set for $Q$. If $j$ names are charged two five-sets, the
[forest schedule](five.md#a-general-cycle-lemma) succeeds for
all the following counts.

| Payment from $M$ | $(h,q,d,p)$ | Range |
|---|---|---|
| None | $(2j,3,4-j,0)$ | $0\le j\le3$ |
| Triple and one site | $(2j+1,3,4-j,0)$ | $0\le j\le2$ |
| Pair | $(2j,3,3-j,1)$ | $0\le j\le2$ |

This proves the second assertion. Run
`leancap-run python3 -B upper25_five_rows.py` to [check the ten
choices and ten schedules](upper25_five_rows.py).

# Stahl's conjecture for five-subsets

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

For $n\ge10$, let $KG(n,5)$ have the five-subsets of $[n]$
as vertices, adjacent when disjoint. A coloring assigns a set
of distinct names to each vertex, with adjacent vertices using
disjoint names. Its price is the total number of names used.
Let $q\ge1$ and $0\le r\le4$ be integers. Give point $i$ any
nonnegative integer weight $e_i$, and put $W=\sum_i e_i$.
Then the minimum price at demand
$$
                      5q-r+\sum_{i\in S}e_i
$$
on every vertex $S$ is **$qn-2r+W$**. In particular
$$
                    \chi_b(KG(n,5))
                   =2b+(n-10)\lceil b/5\rceil
                     \qquad (b\ge1).
$$

This is a computer-assisted proof. We give the reduction to the
earlier finite results, the exact partition of the last cases,
and the argument from those cases back to every demand. The
links below are part of the proof. In particular the numerical
arguments use the structural hypotheses proved in the linked
sections.

The [later reconstruction](Rank-Five-Audit.md#verdict) checks the
finite dependencies, including the [additional smaller-order
tests](Rank-Five-Supplement.md#checked-runs) and [two repairs at
fifteen](Fifteen-Repairs.md). Those repairs are in the linked proofs.

## One demand suffices

A site of demand $b$ can use a subset of any longer list.
Here is the two-name descent for a uniform $b$-fold coloring,
$b\ge2$. Delete two fixed names from the palette. If a list
contained neither, drop its smallest entry. If it contained
both, insert the smallest surviving name absent from that
list. Otherwise do nothing more. There are at least $2b$
names because some two sites are disjoint. The inserted
name, if present at any neighbor, was the neighbor's smallest
entry and was dropped. Thus disjointness is preserved and
we get a $(b-1)$-fold coloring on two fewer names.

Copying the coloring $S\mapsto S$ in disjoint palettes $q$
times and descending $r$ times gives the upper bound for zero
weights. Conversely a saving at any residue descends to a
saving at $r=4$. We shall exclude that one.

Suppose therefore that $5q-4$ costs at most $qn-9$. Choose
the least failing $n$, then the least $q$. At $n=10$ the
graph is a matching, and $q=1$ is the ordinary Kneser
theorem. In particular $n>10$ and $q>1$. Pad to $qn-9$
names. Regard each name as an intersecting family. Enlarge
every family with a common point to the full star there.
If there are $a_i$ full stars at $i$, restriction off $i$
gives $a_i<q$ and some $a_i=0$, since otherwise an entire
natural layer could be removed. On removing all the stars,
write $w_i=q-1-a_i$ and $M=\sum_i w_i$. This gives
$$
   n-9+M\ \text{intersecting families covering each }S
   \text{ at least }1+w(S)\text{ times}.
$$
Here $w(S)$ is the sum on $S$. Minimize $M$ among these
savings with $0\le w_i\le q-1$. Completing the weights to
their maximum by stars gives a uniform saving, so that the
maximum is still $q-1$. A star at a positive point would
let us lower $M$. A star at a zero point would let us
restrict off its center and complete to a uniform saving at
a smaller order. Thus we can take all families maximal
intersecting and nonstar. This is the
[minimum-mass first failure](heavy.md#theorem) used below.

## From the original colors to one list of rows

The [joint reduction](five.md#theorems), up to and including
the [order-26 test](Upper-26.md#statement-and-notation), leaves
$16\le n\le25$. The combined [arithmetic replay](five.txt)
ends at this intermediate step. A full run of `five.py`
reproduced all 236 lines at `508131592`. In this interval
[at most four marked points](four-marks.md#theorem) are
impossible, [the mass is at most ten](mass-ten.md#theorem),
[all weights are at most two](no-triple.md#theorem), and
[at most one is double](one-double.md#theorem). The
[ordered-comparison proof](Five-Lift-Parity.md#theorem)
excludes sixteen. It is important here to exclude a **first**
failure at each order. The restrictions used in these proofs
can invoke the formula at every smaller order.

For $17\le n\le25$ let $c(X)$ count families whose every
member meets a four-set $X$. The
[shorter-trace bound](Upper-25-Cores.md#theorem) gives
$c(X)\ge w(X)$. Call equality a deficiency. The
[conflict calculation](Upper-25-Five.md#theorem) gives a
deficiency where none of the families still present off $X$
has five extensions $X+y$. Fix that $X$.

On $Y=[n]\setminus X$, take the intersection of the members
of each nonempty restricted family. This is its core. A point
$y\in Y$ is in the core precisely when $X+y$ is in the
original family, by maximality. In particular each core has
size at most four. At least one has
[size four](Upper-25-Deficient.md#theorem), and
[at least four](Upper-25-Three-Rows.md#theorem) have size
at least two. Every point $y$ occurs in at least $1+w_y$
cores, since $X+y$ needs $1+w(X)+w_y$ names and the
$c(X)=w(X)$ absent families can pay only $w(X)$.

[Pay and delete the singleton cores](Upper-25-Quartic.md#result).
Keep each remaining nonempty core as a prescribed row, keeping
its size even if its family disappears. Let $l$ be the order
left, $a$ the remaining weight, $T$ the list of the $t$ row
sizes, and $z$ the number of other names. Then
$$
 z=l-5+a-t,\qquad
 \deg_{\rm rows}(y)\ge1+w_y.
$$
Here $w$ now denotes the remaining weights. A prescribed name
can serve only sites containing its row. The $z$ unprescribed
names must therefore supply at least
$$
                    1+w(S)-\#\{R:R\subseteq S\}
$$
at each five-set, counting row multiplicities. For the size
bounds one can use the [nonstar completions](retained-five.md#a-restriction-bound-in-every-rank).
The [matching at thirteen](Seventeen.md#what-the-prescriptions-must-do)
and [sign comparison at fourteen](Eighteen.md#proof) give
$l\ge15$. In particular this takes care of orders seventeen
and eighteen.

## Excluding the last fifteen profiles

The [list of fifteen profiles](Eighteen.md#the-remaining-fifteen-profiles)
uses [signed center counts](Upper-25-Adaptive.md#theorem),
[majority on two columns](Two-Column-Majority.md#paying-down-to-two-distinct-marks)
and [centers away from the marks](Upper-25-Unmarked.md#theorem).
These impose $a=3,4$ and $t-a=1,2$. Here is the partition by
which proof applies. A string records the row sizes with
multiplicity.

| $l$ | $a$ | $t-a$ | $T$ | Exclusion |
|---:|---:|---:|---|---|
| 15 | 3 | 2 | 24444, 33444, 34444, 44444 | [Two units](Upper-25-Paying-Rows.md#result) |
| 16 | 3 | 2 | 34444, 44444 | [Two units](Upper-25-Paying-Rows.md#result) |
| 16 | 4 | 2 | 224444 | [Two short rows](Upper-25-Two-Short.md#theorem) |
| 17 | 4 | 2 | 234444 | [Two short rows](Upper-25-Two-Short.md#theorem) |
| 18 | 4 | 2 | 244444, 334444 | [Two units](Upper-25-Paying-Rows.md#result) |
| 19 | 4 | 2 | 344444, 444444 | [Two units](Upper-25-Paying-Rows.md#result) |
| 15 | 4 | 1 | 34444, 44444 | [Four assignments](Upper-25-Five-Rows.md#theorem) |
| 16 | 4 | 1 | 44444 | [Three marks](Upper-25-Last-Profile.md#theorem) |

Here are the mechanisms behind the partition.

* With $t=a+2$ the $z=l-7$ names are one short of the price
  for two units. Pay $a-2$ rows at their marked points. The
  two units left still force $l-6$ names even when all four
  surviving rows can serve their extensions. The delicate case
  uses [one order of the names](Upper-25-Two-Triples.md#projecting-the-two-row-signs)
  for all the mixed sites. If ordinary short rows include a
  pair beside another short row, [force two payments from
  large classes](Upper-25-Two-Short.md#forcing-two-payments)
  and use Schrijver on the original ground instead.
* With $t=a+1$ at fifteen, reserve four rows and charge four
  other names by their exceptions at chosen centers. Even the
  [medium classes](Upper-25-Five-Rows.md#buying-one-more-assignment)
  admit cheap charges. Any three resulting payments lead to a
  cycle missing all the unpaid rows and exceptions.
* At sixteen the row incidences are exact. Pay one row at a
  marked point. On thirteen ordinary points the same labels
  have to satisfy all the pair bounds. The [ordinary palette
  tests](Upper-25-Palette-Thirteen.md#theorem) and the
  [singleton case](Upper-25-Palette-Singleton.md#theorem)
  let us [fill on the row symbols](Upper-25-Three-Marks.md#two-singletons-outside-the-rows)
  while preserving the ordinary names. The resulting signed
  chains miss a facet forced by alternating parity. Hence at
  least eleven names are necessary and $z=10$. A
  [second proof on shorter cycles](Six-Names.md#theorem)
  uses the nonstar completions. There the deciding inequality
  is a [seven-incidence shortfall](Six-Names.md#the-seven-incidence-gap).

This exhausts the first failures. The uniform assertion now
holds for every $n,q,r$ by descent. For arbitrary weights set
$H=\max_i e_i$. Adding $H-e_i$ stars at $i$ would convert a
saving into one at uniform demand $5(q+H)-r$. In the other
direction add $e_i$ stars at $i$ to an optimal uniform
coloring. This proves the theorem.

## Checks for the final reduction

Run the following from this directory using Python with
assertions enabled and python-sat 1.9.dev27. The scripts
for the earlier stages, including the weight, conflict and
matching bounds, are given at the linked proofs. These four
runs check the numerical part from the adaptive selection of
rows through the last palette bounds.

```sh
leancap-run python3 -B upper25_adaptive.py
leancap-run python3 -B upper25_five_rows.py
leancap-run python3 -B upper25_palette_thirteen.py
leancap-run python3 -B upper25_palette_singleton.py
```

The first run leaves 27 of 98 profiles before the majority,
unmarked-center and fourteen-point exclusions. The second
checks ten selections and ten cycle schedules. The last two
test five variants on 47 shapes each. Two shapes per variant
have coincident sites. The other 225 instances are refuted
with 91,636 additions verified by reverse unit propagation,
including the redundant two-extra-name run. These are checks
of the finite subproblems. The reduction to those subproblems
and the signed-chain arguments are mathematical proofs.

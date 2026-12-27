# Four extensions at every deficiency

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

In a minimum-mass first failure at $16\le n\le25$, take maximal
families. For **every** four-set $X$ with $c(X)=e(X)$, some family
not counted by $c(X)$ contains at least four extensions of $X$.
There are [at least 126 such four-sets](Upper-25-Cores.md#theorem).
This extends the [sixteen-point theorem](Lower-Deficient.md#theorem)
over the entire remaining interval.

## Keeping the incidence condition under deletion

Use the [notation and inequalities](Upper-25-Cores.md#counting-the-opposite-cores)
at $p=4$. There are $m-5+w$ nonempty restrictions to $Y$, of which
$z$ have empty core, $s$ have singleton core and the others have
core sizes $T$. Here $12\le m\le21$ and $1\le w\le10$. As before
$z\ge1$, since replacing all by stars would leave center counts
minus weights of sum $m-5$ whose five smallest sum to at least one.
Assume all sizes in $T$ are two or three. A core containing $y$
corresponds precisely to membership of $X+y$ by maximality. Thus
every point $y$ belongs to at least $1+e_y$ cores, counting singletons.

Pay singleton names out of the weight at each center until no further
such payments are possible, dropping these names and subtracting the
corresponding demand. With the unpaid singletons delete their centers
and drop their names, one per point deleted, padding with unmarked points
in case of repeated centers. Stop this second operation when there are
twelve points or all singletons have been used. The remaining weight
never exceeds ten, so padding is possible.

Write $l,a$ for the resulting order and weight. We still have
$l-5+a$ names and the same incidence condition with the reduced weights.
To see this, keep all the prescribed cores in $T$. If a point in a
core is deleted, that restriction vanishes and we can replace the lost
points of its prescribed core arbitrarily on the remaining ground.
Thus we count even empty restrictions with their prescribed labels.
The $z$ names initially without cores still carry no prescription.

## Stopping at twelve

The [covering argument](Lower-Deficient.md#a-covering-condition-on-the-cores)
works verbatim for prescribed cores. It only uses that all members
contain their prescription, and that every point has at least the
required number of incidences. In particular the graph of the
nonsingleton cores needs at least six points to cover.

Here also four prescribed pair or triple cores with the pairs mutually
disjoint are impossible. For clarity, the [four-list proof](Lower-Four-Lists.md#a-retained-class-covering-the-unused-points)
applies directly to the prescriptions. If they cannot be hit by one
matching their union has size at most eight by the
[final Hall argument](Lower-Four-Lists.md#finishing-the-matching).
They cannot all be pairs. For any two outside points the incidence
condition provides at least one plus the weight many retained labels
containing each. If the label sets are disjoint, deleting these two
points and dropping that many labels gives the same complementary-pair
contradiction on ten points. At most two retained labels can have size
at least two by the same Erdős–Ko–Rado count. They cannot cover all
pairs of at least four outside points with prescriptions of size at most
three. A matching hitting the four prescriptions contradicts
[ten losses](ten-losses.md#theorem).

Consequently the [pair and triple argument](Lower-Deficient.md#pair-and-triple-cores)
leaves only $T=(3,3,3)$. Return to the original $Y$ with these same
sizes. The original excess in incidences over $1+e_y$ sums to
$\sum_{t\in T}(t-1)-5-z=1-z$, so $z=1$ and all incidences are
exact. The same clique graph still needs six cover points, by taking
$B$ of size $m-5$ in the covering argument. Thus the triples are
disjoint. The [three-block proof](Lower-Three-Blocks.md#where-the-colors-are-forced)
now applies with $m-9$ points outside the three blocks in $Y$.
Its restriction on each singleton family there is proved separately
at each outside point. The final matching still uses only $X$ and
eight block points. This excludes the last case.

## Cycle tests above twelve

Here all singletons have been dropped, so
$$
      l=5+z+|T|-a,\qquad
      B=zH_l+R_l(T)-\binom l5-a A_l\ge0.
$$
Again use [nonstar completion](retained-five.md#a-restriction-bound-in-every-rank)
on the $z$ classes. Their total shortfall from Hilton–Milner size is
at most $B$ after completion. If $4+a$ prescribed cores can be hit by
edges of a linear forest then Schrijver gives a contradiction. Indeed
complete the forest to a cycle to leave only $l-9$ names on the stable
sites. The [forest schedule](five.md#a-general-cycle-lemma) on the
largest $4+a$ sizes and the numerical inequalities leave 359 distinct
rows $(l,a,z,T,B)$, all with $a\le4$.

A useful general test is the following. With $l-5+u$ colors required
to cover each five-set at least once, suppose $h$ colors each have
a compulsory pair, allowing repetitions. If
$$
  h-\lfloor h/3\rfloor\ge4+u,\qquad
  l-\lfloor h/3\rfloor\ge10,
$$
this is impossible. In the simple graph of the chosen pairs, delete
a vertex of degree at least three as long as possible. In each
remaining cycle delete one vertex, leaving a linear forest. These
deletions cost at most $\lfloor h/3\rfloor$ vertices, since the
high-degree steps and the cycles charge disjoint groups of at least
three edges. The $h$ colors all vanish on the stable sites of the
resulting cycle completion, contradicting Schrijver.

Pay units of weight by distinct incident cores, matching as many as
possible, and write $u$ for the unpaid weight. We have $u\le1$,
and $u=0$ for $a\le2$. Indeed a set of $d$ marked points of
total weight $d+b\le4$, $b=0,1$, has at least $2d+b$ incidences
with cores of size at most three. Dividing by $\min(d,3)$ and
rounding up gives at least $d+b-1$ distinct neighbors and at
least $d+b$ if $d+b\le2$. Apply Hall to the weight units.

This leaves $j=|T|-a+u$ prescriptions. Disregard the residual weights
to apply the general test if $j\ge5+2u$, taking $h=5+2u$.
Alternatively try the forest schedule on $4+u$ of the $j$ smallest
original sizes, taking the largest among these $j$. The actual surviving
sizes dominate them. If both possible unpaid weights are excluded
the row is impossible.

## The finite incidence check

Run `leancap-run python3 -B upper25_deficient.py`
([source](upper25_deficient.py)). The last two tests leave 28 rows.
In every row $\sum_{t\in T}t-l-a$ is zero or one. Thus each
marked point has degree $1+e_y$ and each other point degree one,
apart from at most one extra incidence. The script tries each weight
partition with at most one double, placing any extra incidence at
each point in turn up to symmetry of unmarked points. In the list of
cores, record each point of degree at least two on every possible
subset of columns of its degree, respecting sizes. Sort columns by
size and incidence mask after each step. The remaining free slots
are occupied by distinct unmarked points, uniquely up to renaming.
There are 76,341 patterns counted with possible repetitions.

In all rows $|T|\ge a+3$. With strict inequality, in every pattern
one can pay some units by incident names and hit $4+u$ remaining
cores by a linear forest, where $u$ is the weight left by these
particular payments. The routine `cycle` tries the payments in all
orders until success. The routine `hit` takes each possible internal
edge of the next prescription or skips it, rejecting any edge producing
degree three or closing a cycle. A chosen edge discharges all prescriptions
containing it. To seek a matching it simply requires both ends unused.

## Matching in the eight tight rows

When $|T|=a+3$, we have $z=l-8$. Here are all rows with the
prescriptions written as strings.

| $l$ | $a$ | $T$ | $B$ |
|---:|---:|---:|---:|
| 13 | 2 | 33333 | 253 |
| 13 | 3 | 223333 | 43 |
| 14 | 3 | 233333 | 224 |
| 14 | 3 | 333333 | 59 |
| 15 | 3 | 333333 | 522 |
| 15 | 4 | 2233333 | 27 |
| 16 | 4 | 2333333 | 252 |
| 17 | 4 | 3333333 | 588 |

At thirteen and fourteen the routine `short` finds $l-12$ unmarked
points to delete and a matching on the rest that together kill at
least $l-8$ prescriptions. This leaves at most $3+a$ names on
the matching, impossible.

For $a=4$ the script finds a matching hitting four prescriptions
in every pattern. Reserve those four names. At fifteen and sixteen at
least $z-3$ of the $z$ completions are Hilton–Milner, using
$B<4(H_l-T_4(l))$ in the [capacity table](five.md#normalization-and-capacities).
At seventeen at least five are Hilton–Milner and a sixth reaches
1344, since $H_{17}=1491$, $T_4(17)=1372$ and $B=588$.
That sixth has at most two exceptions at a center. Indeed all types
through three and the triangle fall below 1344. With four leaves and
$j\ge3$ exceptions the same table's proof gives at most
$1325+j+\binom{12-j}{4-j}\le1337$, using zero for a negative
lower index and $j\le12$.

Thus take $z-3$ assignments costing at most seven exceptional sites
altogether, and assign the $|T|-4$ nonreserved cores for free.
There are $l-12+a$ assignments. Use the
[paid deletion rule](Upper-25-Cores.md#the-first-deletion) to reach
twelve, then drop the four reserved names. Any reserved core still
present keeps its matching edge. Complete those edges to a matching.
With remaining weight $v$ only $3+v$ names remain and there are at
most seven losses.

Finally at fifteen with $a=3$, at least four completions exceed
triangle size since $B=522<4(H_{15}-K_{15})$. Assign these four to
centers with [at most four exceptions or a quadruple and one outlier](projection.md#longer-lists).
Some point $y$ has at least $1+e_y$ assignments. Drop this many
there and delete $y$, putting $b=e_y$. Every point has exact core
degree, so this also kills $1+b$ triples. Delete two more unmarked
points chosen to hit two further triples. Indeed at least eleven
unmarked points other than $y$ belong to cores and each lies in
exactly one. At most $2(1+b)\le6$ of those points are in already
killed cores.

Now drop all six triple names to leave $3+(3-b)$ names for
weight $3-b$. At most $3-b$ triples need to be hit, along with
$q$ quadruple lists and at most $4(1+b)-3q$ individual sites,
$0\le q\le1+b$. For $b=0$ even a surviving quadruple costs at
most four sites on a matching, and three triples can always be hit.
For $b=1,2$ use the [mixed table](mixed-lists.md#theorem) with
two triples or one respectively. In every case at most nine losses
remain. This proves the theorem.

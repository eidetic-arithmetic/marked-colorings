# A linear forest and five further sites

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

A linear forest of at most five edges can be extended to a
cyclic order making $h$ prescribed five-sets unstable, provided
$$
                    h+|E|\le10 .
$$
Here $E$ is the initial edge set. A set is unstable if it
contains a cycle edge. Also, **one pair and five triples**
can be made unstable by a linear forest with at most six edges.
One may add two further five-sets to this list of prescriptions.
These assertions hold on any finite ground with at least three
points, with repetitions allowed among the sets.

Run `leancap-run bash replay-five-edges.sh`.
The [finite check](five_edges.cpp) uses at most 21 points.
An [application to the unpaid mark](#one-unpaid-mark-at-fifteen)
needs no information on the locations of the large centers.

## Crossing almost every edge

Use [the cut rule](five.md#a-general-cycle-lemma). We can add
an edge in an unhit five-set if fewer than eight edges cross
it. With fewer than six crossing edges we can even require the
new edge to avoid crossing a specified second cut. The
construction remains a linear forest at each step. Such a
forest extends to a cyclic order by joining its components,
including isolated vertices.

First add edges until there are at most five unhit sets.
This takes us to at most five edges. If there are fewer than
five edges or fewer than five unhit sets, the last step has at
most eight predecessors. When there could be eight, use the
first addition to avoid crossing the last cut.

Now let there be five edges and five unhit sets. Order the
sets from most to least crossing edges, breaking ties arbitrarily.
The last two steps may have eight and nine predecessors.
If the last set crosses at most three initial edges,
protect the penultimate set on the first addition. If the last
two each cross at most four initial edges, protect the last. Thus we need
only consider lists in which the first four sets **cross all
five edges**, and the last crosses at least four. Here crossing
means containing exactly one endpoint.

Each of the first four uses at least three points of the
nontrivial paths, since a vertex can account for at most two
crossings. The last uses at least two. Besides at most ten path
vertices this takes at most $4\cdot2+3=11$ points. Unused
points can be ignored since additions use only points of
the prescriptions.

## Enumerating the remaining lists

For each partition of five into path lengths, take the paths
on consecutive blocks. Record a five-set by a mask on the paths
and a choice of extra points off them. Keep masks meeting no edge
twice, counting the cuts crossed as above. Use nondecreasing
path masks for the first four sets. Among points off the paths
with the same memberships in previous sets, take a prefix of
each such block, since permuting within the block changes
nothing. Each new set splits the block into two further blocks.

| Path lengths | Lists |
|---|---:|
| 5 | 76,805 |
| 4,1 | 253,137 |
| 3,2 | 251,933 |
| 3,1,1 | 644,160 |
| 2,2,1 | 881,846 |
| 2,1,1,1 | 2,250,408 |
| 1,1,1,1,1 | 5,864,320 |

For the further assertion start with the prescribed pair as
one edge. Use the same enumeration with five triples in place
of the five sites, with any path mask other than the whole
pair. A triple already containing the pair can be replaced by
an arbitrary other triple or omitted. There are **268,817**
lists. Two five-sets can be added afterwards since they have
at most six and seven predecessors. This works also for six
triples by choosing any pair inside the first.

For each list `extend` takes the first prescription still unhit.
It tries edges joining endpoints in different components.
An isolated vertex is its own opposite endpoint. After joining
the two endpoints, the two opposite endpoints become partners.
Delete from the remaining list every prescription hit by the
new edge. Every list admits a sequence of additions.

## One unpaid mark at fifteen

Take any list of intersecting families of more than 726
five-sets on fifteen points. For each family $F$ choose a point
of maximum degree. Collect all exceptions, meaning members
missing this point, and restrict to **any fourteen** points.
Write $C=\sum_F(1001-|F|)$. A cycle on those fourteen points
makes every surviving exception unstable together with the
following additional prescriptions.

| Bound on $C$ | Additional prescriptions |
|---:|---|
| 1353 | a pair |
| 1353 | a triple and one five-set |
| 1323 | a triple and two five-sets |

Discard classes with no exceptions. Charge 125 per singleton
exception by Hilton–Milner. For the rest use the
[table of charges, lengths and common intersections](link.md#keeping-the-number-of-exceptions-in-the-price-table)
and the [large-list splits](paid-fifteen.md#charging-the-lists)
on the original ground. A lost prescription needs no edge.
The [checker](five_edges.py) tries all multisets of allowed
rows within the budget. For each it tests the possible splits
in the following order of methods.

| Method | Comparisons |
|---|---:|
| Original forest schedule | 18,049 |
| Schedule the shorter traces first with at most five edges, then use the theorem | 675 |
| Six triples or a pair with five triples, plus up to two sites | 1 |
| [Seven pairs](paired-fourteen.md#theorem) with a prescribed pair | 111 |
| Seven pairs with a prescribed triple | 1,092 |

In a [minimum-mass first failure](heavy.md#theorem) at fifteen
with one surplus and six small classes, **no medium class
can offer the unique unpaid point**. Indeed the total large
charge is at most $3003-6\cdot275=1353$. Offer all three
vertices of each triangle and the fixed center of every
other class of size 672 through 726, with the [usual traces](wide-fifteen.md#theorem).
The second outlier costs 30, giving the lower budget 1323.
If the unpaid point is offered, replace the class there and
all large classes by stars and delete the surplus point. Five
classes now cover all the stable five-sets of the cycle, in
contradiction to Schrijver's theorem.

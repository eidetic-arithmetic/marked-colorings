# Prescribing the number of names lost at every point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Exact feasibility

Let $k\ge5$, $N\ge2k$, and let $t,s$ be integers with
$$
                 t\ge2,\qquad 0\le s\le2k-4t+3 .
$$
There exists a proper coloring of the $k$-sets of $N$ points,
using exactly $N-2k+2+s$ names, in which every point deletion
loses at least $t$ names **if and only if**
$$
                       (t-1)N\le ks-2k+1.                   \tag{1}
$$
Proper means disjoint sets get different names. Losing a name at
a point means all sites of that name contain it. The case $s=k-1$,
$t=2$ is the tight count in [the one-name threshold](Sharp-Palette-Growth.md#theorem).
Here the excess over Kneser's number and the minimum loss can
both grow.

## Counting after removing a matching

Write $h=k+2-2t$, so $s\le2h-1$, and put $r=N-2k+2+s$.
The core of a name is the intersection of its sites.
If a coloring exists, $tN\le kr$ by counting incidences with
the cores. In particular $s\ge2t-2$ since $N\ge2k$.
Thus $h\ge3$, as $h\le2$ would give both $t\ge3$ and $s\le3$.

While some unused name has between two and $h$ remaining
core points, reserve this name and remove two such points as
a matched pair. If $u$ pairs have been taken, at most $s-u$
unused names have more than $h$ remaining core points.
Indeed we may suppress all $u$ reserved names by putting the
pairs consecutively on a cycle. To suppress $s+1$ names,
if possible, first do this and then prescribe $s+1-u$
edges inside the remaining large cores, skipping any core
already containing an edge. The [linear forest lemma](five.md#a-general-cycle-lemma)
applies because at most $s-u\le2h-1$ earlier edges lie
on the remaining ground. This would leave too few names
on the stable sites by Schrijver's theorem, which also
gives $u\le s$ directly.

Each reserved core still has at most $h-2=k-2t$ remaining
points. Hence when the process stops
$$
 t(N-2u)\le u(k-2t)+(s-u)k+r-s,
 \qquad (t-1)N\le ks-2k+2.
$$
Equality would give $r-s$ names each with one remaining core
point, and every other name would have original core size at
least $h$. Choose $2k-2$ points avoiding those $r-s$ centers.
Their sites require
$$
   \binom{2k-2}k\le s\binom{2k-2-h}{k-h}.
$$
The ratio of the binomials is
$\prod_{j=0}^{h-1}(2k-2-j)/(k-j)$. Its first two factors
give $4-6/k$, and each later one is at least two. Thus
the ratio exceeds $2h-1$ for $h\ge3$, a contradiction.
Integrality proves (1).

## All feasible orders

Assume (1), so $s\ge2t$. Take the usual coloring with $N-2k+1$
ordered centers and a final class on the $2k-1$ other points.
We will give $s$ distinct sites their own fresh names. The
centers should occur on at least $t-1$ of these sites and
the other points on at least $t$. The total required number
of slots is
$$
           (t-1)N+2k-1\le ks.
$$
To ensure that the sites are distinct, select $s$ of the
$2k-1$ other points and place them in a cyclic order. In
each of the $s$ rows use a different cyclic interval of length
$$
                    L=\max(t,k-(N-s)).
$$
This works because $t\le L\le k$ and $L<s$. Each selected
point occurs $L$ times. When $L>t$ fill each row with all
$N-s$ remaining points.

When $L=t$, process the remaining points in any order,
writing each into the next $t-1$ or $t$ rows in a single
cyclic traversal repeated as needed. No point repeats in a
row. The loads differ by at most one, so none exceeds the
available $k-L$ slots. Fill each row to size $k$ using any
remaining points outside the selected $s$ that it lacks.
There are enough since $N-s\ge k-L$.

The initial intervals still distinguish the rows. Giving
each row a new name preserves properness. Even the last star
and the final class had at least $\binom{2k-1}{k-1}>s$ sites,
so all old names remain. Each center still kills its old star,
and the prescribed multiplicities give the required loss
at every point.

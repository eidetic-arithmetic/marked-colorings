# Each further independent cycle costs a whole boundary

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp inequality in every rank

Let $\mathcal F$ be any family of distinct $k$-sets, $k\ge2$.
Let $P$ be the matrix of inclusion of $(k-1)$-faces in these
sets. Use unsigned incidence over $\mathbb F_2$, or oriented
simplicial incidence over any field. A cycle means a vector
in $\ker P$ and a circuit is the support of a nonzero cycle
minimal under inclusion. Join two members if they occur in
a common circuit. Let $b$ be the number of resulting components
that contain a circuit, and put $h=\dim\ker P$. Write $d_A$
for the number of members containing the $(k-1)$-set $A$.

**The total excess of face degrees above two satisfies**
$$
                    \sum_A(d_A-2)_+\ \ge\ k(h-b).              \tag{1}
$$
This holds separately in each component. It holds also for a
finite family of oriented simplices of one dimension in an
abstract simplicial complex. No purity or connectivity assumption
on the smaller faces is needed.

For a connected family containing a circuit, every face in
the shadow has degree at least two. Thus (1) is equivalently
the rank bound
$$
            \operatorname{rank}P\ \ge            \frac2k\,|\partial_{\rm sh}\mathcal F|-1,
$$
where $\partial_{\rm sh}$ denotes the lower shadow.

Both bounds are sharp for every $h\ge1$. Fix a $k$-set $L$,
take $h+1$ additional points $z_i$, and use all
$(L-x)+z_i$ for $x\in L$. Any two groups indexed by $i,j$
form a circuit, the difference of the two oriented simplex
boundaries on $L+z_i,L+z_j$ with the $L$ terms canceled.
Indeed the rows involving $z_i$ force all coefficients within
one group up to a scalar, since two different facets meet
in one such row. Normalize by the indicated boundary.
The rows in $L$ then require the sum of the scalars to vanish.
Thus the nullity is $h$ and the only excess occurs on the
$k$ rows in $L$, each of degree $h+1$.

## Adding one cycle

Work first in a connected component with a circuit. Start
with one circuit as the current family. Until the component
is exhausted, take a circuit $C$ meeting both the current
family and its complement, minimizing the number of new
members. Such a circuit exists by connectedness. Add the
nonempty set $N$ of its new members.

**The nullity increases by exactly one.** Modulo the span
of the current columns, the columns in $N$ have a dependence.
No nonempty proper subset can be dependent modulo that
span. Indeed it is independent before quotienting, as a
proper subset of $C$. A dependence modulo the current span
would therefore give a circuit meeting both families and
using fewer new members. To see this, take an independent
basis from the current columns and a minimal dependent subset
of its union with the given new columns. This proves the
claim. The initial circuit has nullity one, so there are
exactly $h-1$ additions in a component of nullity $h$.

Take a cycle supported on $C$ and restrict its coefficients
to $N$. Its boundary is nonzero since $N$ is a proper subset
of the circuit. This boundary is also the negative of the
boundary on the old part. Its support therefore consists
entirely of **old** faces. Every old face already present is
in at least two old members, since the current family is a
union of circuits.

The boundary on $N$ is itself a cycle of $(k-1)$-sets,
using the augmented boundary at singletons. Every nonzero
such cycle has support at least $k$. Indeed one member
requires a different partner at each of its $k-1$ faces.
Each of these at least $k$ old rows now acquires at least
one new incidence, all counted as excess. This proves (1)
on the component.

Every dependence is a sum of circuit vectors, by canceling
one nonzero coefficient at a time using a circuit in its
support. Hence nullities add over components. Excess is
superadditive when combining degrees, giving (1) in full.

## Application to disjoint misses

For the [interlacing matrix](Symplectic-Interlacing.md#the-result-in-every-rank)
on $k$-sets, a single circuit component has $h\ge k$.
Thus that component alone has at least $k(k-1)$ excess
incidences above degree two.

In particular take a partial proper three-coloring on the
five-sets of twelve points with the
[cone hypotheses](Cone-Squares.md#the-bounds). Every six-set
contains a colored site, active misses have private four-faces,
and for each inactive miss all its disjoint partners contain
a common exterior point. Count $d_A$ using only inactive
misses. **If $\sum_A(d_A-2)_+\le19$, there are at least 90
misses.** The same conclusion holds when this bound holds
separately within each circuit component. This imposes no
upper bound of two on individual face degrees.

# The exact threshold for gaining one name

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $k\ge5$ and $N\ge(k-1)(k-2)$. Color the $k$-subsets of an
$N$-set so that disjoint sets get different names. If deleting
any one point leaves at most $N-k-1$ names, then **at most
$N-k$ names occur**. The threshold on $N$ is sharp for every
such $k$.

The [rank-five proof](palette-growth.md#theorem) gives the upper
bound when $k=5$. We prove it for all higher ranks and give a
common construction one point below the threshold.

## An inequality for a forest

Write $r=N-k-1+t$ for the number of names used. The core of a
name is the intersection of its sites. Each point is in at least
$t$ cores, since these are precisely the names lost on deleting
the point. Thus $tN\le kr$, so $t\le k-1$.

A linear forest having an edge in each of $s$ different cores
suppresses their names on the stable sets of a cyclic order
extending the forest. Schrijver's theorem requires at least
$N-2k+2$ names there, so $s\le k+t-3$.

Take a maximal linear forest in which each edge is assigned a
distinct name whose core contains it. With $s$ edges it has
$N-s$ components including isolated points. Keep one endpoint
of each component. Every unassigned core contains at most one
kept point, since two would permit another edge. Each assigned
core contains at most $k-1$, since it contains both ends of
its assigned edge. Hence
$$
 t(N-s)\le r-s+(k-1)s,\qquad
 (t-1)N\le t-k-1+(k+t-2)(k+t-3).
$$
For $t=2+u$ with $1\le u\le k-3$ the last right side is
$(k-1)^2+2ku+u^2$. It falls short of $(1+u)(k-1)(k-2)$ by
$$
            u(k^2-5k+2-u)-(k-1)>0
$$
for $k\ge6$. Indeed the expression increases on this interval
and is $k^2-6k+2$ at $u=1$. It remains to exclude $t=2$.

## Spend matching edges on smaller cores first

Now $r=N-k+1$. Start with all points. While an unassigned
name has between two and $k-2$ points of its core remaining,
reserve that name and an edge between two such points, then
remove those two points. These edges form a matching. Let $s$
be its size, so $s\le k-1$. Every reserved core has at most
$k-4$ points left.

Of the unassigned names, at most $k-1-s$ have at least $k-1$
core points left. Otherwise suppress $k-s$ of these names on
the remaining points, together with the reserved matching.
Indeed the [linear forest lemma](five.md#a-general-cycle-lemma)
lets us give each such core an edge or use an existing edge in
it. There are fewer than $2(k-1)-2$ prior edges at every step.

All other unassigned cores have at most one remaining point.
Counting core incidences on the remaining points gives
$$
 2(N-2s)\le s(k-4)+(k-1-s)k+r-(k-1),
 \qquad N\le(k-1)(k-2).
$$
At equality every bound is tight. There are $r-(k-1)=N-2k+2$
names with one remaining core point. Avoid those points and
take $2k-2$ of the others. Only the other $k-1$ names can be
used there, and their original cores all have size at least
$k-2$, including each reserved pair and its $k-4$ remaining
core points. This would require
$$
                    \binom{2k-2}k\le(k-1)\binom k2,
$$
false for $k\ge5$ by the value at five and successive ratios.

## One point below

Take $N=(k-1)(k-2)-1$. Designate $N-2k+1$ ordered centers
and leave $2k-1$ further points. Color a site by its first
center if present and otherwise by one final name. This is
proper.

On $k-1$ auxiliary vertices double every edge of a cycle and
add one more edge between two distinct vertices. Identify the
$2k-1$ edges of this multigraph with the further points. At
each auxiliary vertex collect the points corresponding to
its incident edges. The resulting sets have sizes four and
five. Extend each to size $k$ using the ordered centers, each
once in total. Indeed the number needed is
$$
               k(k-1)-2(2k-1)=N-2k+1.
$$
The resulting $k-1$ sites are distinct by their edge sets.
Give each its own fresh name. No original name disappears,
since even the last center has at least $\binom{2k-1}{k-1}$
sites before the change.

There are now $N-k+1$ names. Every center belongs to its
old core and one new core, and each further point to two
new cores. Thus every deletion leaves at most $N-k-1$ names,
as claimed.

## Three arbitrary weights

For every $k\ge5$ and $n\ge(k-1)^2$, the price of demand
$1+e(S)$ on the $k$-sets of $n$ points, with arbitrary
nonnegative integer weights of total $W$ on at most three
points, is **$n-2k+2+W$**. The sharp threshold above concerns
palette growth. This order bound for the weighted problem
need not be sharp.

Suppose a saving uses $p+2+W$ names with $m=n-3$ and
$p=m-2k+2$. Choose one name per ordinary site. Every $n-k$
ordinary points see at most $p+1=n-2k$ names by putting the
three marks with all omitted ordinary points. Add points
one at a time. The first new order is
$n-k+1\ge(k-1)(k-2)$, so the theorem proves that every $v$
ordinary points, $n-k\le v\le m$, see at most $v-k$ names.

Apply the [three-point signed construction](Three-Units-All-Ranks.md#relevant-faces)
to all nonempty faces. The local checks whenever one side
has size at least $k-3$ require only the bound $p+1$ there
and the marked palettes. For smaller sides put
$a=k-1-|A|$, $b=k-1-|B|$, both at least three.
If the ordinary lists differ, use an ordinary cone. If equal,
they have at most $p+\min(a,b)-1$ names by the bound just
proved. Even with the comparison symbol there are fewer
than $p+a+b$ names, so the prescribed boundary vanishes by
dimension. The entire target has at most $m-k+1<m$ symbols,
contradicting [alternating parity](rainbow-pairs.md#counting-interlacing-pairs).
The matching upper bound is the ordinary Kneser coloring plus
one star per weight unit.

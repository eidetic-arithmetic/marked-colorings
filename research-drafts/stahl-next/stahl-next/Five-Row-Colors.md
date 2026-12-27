# Three colors for repeated loss rows

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Random arrivals](Five-Random-Rows.md#short-initial-paths) ·
[Three repeated names](Three-Repeated-Names.md#result)

## The bound

In the [actual marked setting](Opposite-Slices.md#two-distances)
orient a shortest five-unit interval from $X=IK$ to
$Y=JK$, with $X$ and $Z=Y^c$ high. Let $r,q,t$ be the
first distances reaching three, four and five, and $m=n-t$.
Suppose
$$
              2\le m,\qquad m+1<r,\qquad t\ge2m+5 .
$$
On either high side at most **three** short loss rows
can use the same pair of extra names. If in addition
$\lceil t/2\rceil<q$, there are **at most nine short
loss rows in total**.

This removes the earlier assumption $t>9m$.
The loss of a prescribed name has a conditional probability
bound. The resulting density substitutes for a fourth
disjoint choice of arrivals. In particular the result
applies when $m+1<r$, $m\ge2$, $q\ge2r-1$ and $n-q\le2r-2$.
Indeed then $t\ge q+r$ by the [boundary gap](Five-Boundary-Rows.md#the-gap),
and $t-q\le2r-2-m\le q-3$.

## A conditional survival bound

Assume four rows indexed by $D\subset I$ have common
extra losses $L,\lambda$ at $X$. Thus all gain columns
$B_j$ are full. Write $Q,W$ for the two remaining names
on the gain side. Set $p=m+1$. For any $p$-set $S$
hitting $D$, order its departures with a member of $D$
first. Choose $p$ arrivals uniformly without replacement.
With probability **at least $(t-m-1)/(t-1)$** both losses
are retained throughout.

Indeed use the [short initial path rules](Five-Random-Rows.md#short-initial-paths).
Condition on the entire prefix before step $a$,
$2\le a\le p$, with no previous restoration.
A first restoration requires excess two from $X$ at the
preceding vertex $w$, a full step, and excess one at
the new vertex $x$. At $x$ all selected $B$ lists are
present and unselected ones absent. Thus $z(x)$ is even
and nonnegative. Crucially it is fixed by the prefix,
since $z(x)=1-z(w)$.

If $z(x)>0$, two successful restorations would give
neighboring targets with the correct $B$ lists. Between
them at least $s$ names would have to be gained, over
capacity. If $z(x)=0$, $z(w)=1$ and the gains at $w$
are exactly the previously selected $B$ lists and one
further name. To restore a loss while completing the
new list within $s$ gains, that one further name must
belong to the new list. In either case **at most one**
arrival out of $t-a+1$ can give the first restoration.
Multiply the conditional survival bounds to obtain
$$
             \prod_{a=2}^p\frac{t-a}{t-a+1}
                            =\frac{t-m-1}{t-1}>\tfrac12 .
$$

## A coloring of departure sets alone

Color the $p$-subsets of $I$ meeting $D$, with disjointness
as adjacency. Vertices containing all four members of $D$
are isolated and may be colored arbitrarily.
For any other such vertex $S$ the [no-surplus argument](Five-Random-Rows.md#four-disjoint-choices)
applies to **every** choice of arrivals, since a row
in $D-S$ remains available. Explicitly a vertex with
excess two and a surplus on an unselected $B_j$ would
share this name and both losses with the first step on
that row inserting $j$. This gives excess at most $-3$
at distance $p+1>m$, where excess is at least $-1$.
At excess one no surplus is possible by the initial
path rules. Thus any position of excess two can lose
a full selected list by an exchange in $J$, so its
offset is nonnegative and hence at least one by parity.
There is at least one extra gain from $Q,W$.

If some choice of arrivals gives excess two, color $S$
by one such extra gain at a witnessing choice. Otherwise
use a third color. Two disjoint sets cannot have the
same color.

* For a color $Q$ or $W$, take their witnessing arrivals
  $T,T'$, allowing any overlap. The changes from $X$
  share the two losses, the chosen extra and at least
  $s|T\cap T'|$ names on common arrival lists. The actual
  distance is $2p-|T\cap T'|\ge p>m$, so the mutual
  excess is at most $2+2-6=-2$, impossible.
* For the third color, choose two uniformly random
  **disjoint** arrival sets with random orders. Each
  marginal retains both losses with probability greater
  than half, so they can do so simultaneously. Both have
  excess one. Their mutual excess at distance $2p$ is
  at most $1+1-4=-2$, again impossible.

Sets missing $D$ can be colored separately in
$t-4-2p+2$ colors. Here $t-4\ge2p-1$ and the usual
Kneser coloring takes one color per initial point and
a last color on the remaining $2p-1$ points. In total
this gives at most $t-2p+1$ colors on $KG(t,p)$,
contradicting Lovász's theorem. This proves the
multiplicity bound, also at $Z$ by symmetry.

Under the extra middle-rank hypothesis apply
[the count of names](Five-Random-Rows.md#counting-names).
If $t\le9$ the bound on short rows is immediate.
Otherwise the triangle alternative is impossible by the
multiplicity bound, and the two possible repeated
secondary names at each side lose at most four places
in the count. Thus $a$ short rows require
$2(a-3)\le a+3$, giving $a\le9$.

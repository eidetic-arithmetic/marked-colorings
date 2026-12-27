# Rainbow fans on eleven points and a sharp product bound

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A condition on the missed five-sets

Take three intersecting families of five-sets on twelve points.
Choose one of their labels at every covered site. Say a four-set
$A$ is **private** to a missed five-set if that is its only
missed extension. Call it **rainbow** if all three labels occur
among its other seven extensions. Its profile is the ordered
triple of label counts on those extensions.

Suppose every missed five-set has a private four-set, and at
least one private four-set is rainbow. There is a graph of these
rainbow four-sets, defined below. **At least 90 sites are missed**
if in some connected component of this graph the number of
occurrences of each label varies by at most one. For example,
it suffices that all three labels occur at least twice at every
vertex of that component.

More precisely, in this component take a profile $s$ maximizing
the sum of the squares of the counts and permute the labels to
sort $s$ in decreasing order. The following bounds are sharp.

| $s$ | Loss bound | Block sizes at equality |
|:---:|---:|:---:|
| $(3,2,2)$ | 90 | $5,3,3$ |
| $(3,3,1)$ | 100 | $5,5,1$ |
| $(4,2,1)$ | 105 | $7,3,1$ |
| $(5,1,1)$ | 126 | $9,1,1$ |

In fact it is enough that every profile in the component differ
from $s$ by at most one in each entry. At equality the missed sites
are **exactly** a fixed spare point together with $s_i-1$ points
from each of three disjoint blocks of sizes $2s_i-1$. Strict
majorities on these blocks attain the bounds. Indeed on an
extension of a four-set meeting the blocks in the specified
numbers only the extended block can have a strict majority.
A four-set with fewer than $s_i-1$ points in any block cannot
see its label on any extension. The product is connected by
the transitions below. A single exchange in one block can be
made through an intermediate vertex disjoint from both endpoints
in every block, by the block sizes.

When all losses contain a fixed point, every loss automatically
has a private four-set and [a rainbow one exists](#existence-off-a-point).
So in this case any improvement on 90 must have a label count
varying by **at least two in every component**.

## The graph and the spare point

Write $A+x$ for the unique missed extension of a private rainbow
four-set. Choose a triple $T=\{t_1,t_2,t_3\}$ with $A+t_i$ of
label $i$. The complement $C$ of $A\cup T$ in the twelve points
must be missed, since it is disjoint from witnesses of all three
labels. It contains $x$.

Let $C-u$ be any private four-set of $C$. All three sets
$(C-u)+t_i$ are covered and must have label $i$, by disjointness
from the two other witnesses. Consequently $A+u$ is missed,
so **$u=x$**. Thus $B=C-x$ is private and rainbow. Join $A$ to
$B$ in the graph. The same triple $T$ takes $B$ back to $A$,
and the spare point $x$ is unchanged across the whole component.

Each vertex in this component accounts for one distinct miss by
adjoining $x$. On the remaining eleven points, let $P_i(A)$ be
the points extending $A$ with label $i$. Then these three classes
partition the complement of $A$ and give the system in the next
section. This argument only needs a private four-set at the
misses $C$ reached in the procedure. In particular it applies
to a single closed collection of such transitions.

## A product bound for reversible choices

Here is a more general combinatorial statement. On eleven points
$U$ take a nonempty family $\mathcal R$ of four-sets. At each $A$
partition $U\setminus A$ into three ordered nonempty parts
$P_i(A)$. Require that for every choice $t_i\in P_i(A)$,
$$
 B=U\setminus(A\cup\{t_1,t_2,t_3\})\in\mathcal R,
 \qquad t_i\in P_i(B)\quad(1\le i\le3).
$$
There is no coloring hypothesis. Write $n(A)=(|P_i(A)|)_{i=1}^3$.
Choose $E\in\mathcal R$ maximizing $\sum_i n_i(E)^2$, put
$s=n(E)$ and suppose $|n_i(A)-s_i|\le1$ for every $A,i$. Then
$$
 |\mathcal R|\ \ge\ K(s)=\prod_{i=1}^3\binom{2s_i-1}{s_i-1}.
$$
Equality is precisely the product of the three uniform layers
described above, with $P_i(A)$ all points of block $i$ outside $A$.

### Charging the transitions

Use the four groups $E,P_1(E),P_2(E),P_3(E)$ indexed by $0,1,2,3$.
At $A$ record its four intersection sizes $r$, and the matrix
$p_{ji}$ counting the points of $P_i(A)$ in group $j$. For a
transition from $A$ to $B$, let $t$ be the ordered triple of
**group indices** of the selected points. Write $v$ for the
four intersection sizes of $B$. Then
$$
 v_j=(4,s_1,s_2,s_3)_j-r_j-\#\{i:t_i=j\},
 \qquad
 \#\text{choices at }t=\prod_i p_{t_i i}.
$$
On reversal $r,v$ interchange and $t$ stays fixed. A charge
$w(r,v,t)$ antisymmetric in the first two arguments therefore
sums to zero over all directed transitions.

Call $A$ bad if $n(A)\ne s$ or if some point outside both $A,E$
has different part indices there. For each $s$ the
[integer certificates](rainbow_fans.py) give charges satisfying
$$
 K(s)[A=E]+\sum_t w(r,v,t)\prod_i p_{t_i i}
   \ \le\ 1-\tfrac1{100}[A\text{ bad}].                     \tag{1}
$$
To check them run `python3 -B rainbow_fans.py`. The calculation
uses only Python's standard library. Each table gives a common
denominator and the nonzero numerators for $r<v$ lexicographically,
using the concatenation of $r,v,t$ as the key. Negate on reversal
and set the charge to zero at $r=v$. The tables were found by
linear programming with the inequalities (1). Verification only
uses integers.

For the check, list all vectors $r$ with sum four bounded by
the group sizes. Split each remaining group size into three
nonnegative parts in every way for its row of $p$. If $r=(4,0,0,0)$,
the partition is prescribed at $E$. Otherwise require the column
sums to be positive, within one of $s_i$, with squared norm at
most that of $s$. For each such matrix sum over the triples of
group indices with positive multiplicity. The four certificates
in the displayed order test 2191, 1561, 1490 and 519 cases, with
12, 12, 10 and 9 tight inequalities.

Summing (1) gives the claim and even charges a hundredth for
each bad vertex. At equality all profiles equal $s$, so we may
repeat the argument with **every** member as $E$. The parts now
agree wherever two partitions are both defined. For any one
transition $A,B$, every point lies outside $A$ or outside $B$,
so the agreeing parts give a partition of $U$. The two lists
for part $i$ have length $s_i$ each and share exactly the point chosen for that part,
hence block $i$ has size $2s_i-1$. Every member takes $s_i-1$
points of that block. Their number forces the entire product.
Conversely all the indicated choices on such a product are
reversible.

## Existence off a point

Suppose all misses contain $x$. On the eleven remaining points
$U$ we have a full proper three-coloring of five-sets. Some
four-set sees all three colors on its extensions in $U$. Indeed
assign these colors the residues $0,2,4$ modulo six. Give
each six-set in $U$ the label of its complement plus three.
Along inclusions between consecutive levels the labels differ
by $+1$ or $-1$ modulo six. Otherwise the two disjoint five-sets
would have the same color. Use the corresponding signed unit
increment on each oriented edge.

Suppose no four-set sees all three colors. Then in the Johnson
graph on the five-sets the sum of increments around every
triangle, traveling via the intermediate six-set unions, is
zero. For three five-sets in a common six-set the steps cancel.
The other triangles have a common four-set and so see at most
two colors. Each two-step sum lies in $\{-2,0,2\}$ and is
determined by the colors at its ends, proving the assertion.

All closed walks have zero sum. To see this fix a five-set $H$
and use distance $|A\setminus H|$. An edge at a common positive
distance can be replaced through a shared neighbor one step
closer. If the exchanged points are outside $H$, add an unused
point of $H$ to the intersection. If they are inside $H$, remove
an outside point from the union. After this replacement on the
outermost layer, each vertex there has a predecessor and successor
one step closer. Its neighbors one step closer form a connected
graph since the removed outside point and added inside point can
be varied one at a time. Replace the detour by such a path using
the triangles through the outer vertex. This reduces the maximum
distance in the walk.

Consequently the unit increments on the connected two-level
inclusion graph integrate to an integer potential. Complementation
preserves the increments, so changes the potential by a constant.
Being an involution, it must change it by zero. This contradicts
the difference of three modulo six. A rainbow four-set $A$
therefore exists. Any transversal gives the opposite witnesses
as in [the graph construction](#the-graph-and-the-spare-point),
since all extensions avoiding $x$ are covered. These witnesses
force $A+x$ to be missed, making $A$ private as required.

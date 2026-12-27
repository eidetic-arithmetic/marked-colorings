# Three disjoint triples leave six units of slack

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let $T$ consist of five points of nonnegative integral weights
$w_i$ totaling $W$. Let $\mathcal H$ be a family of subsets of a
disjoint set $U$, closed under taking subsets. Call its members
active. On each five-set whose ordinary trace (its intersection
with $U$) is active, use a palette of $1+$ the weight on the set.
Disjoint sites use disjoint palettes. Suppose the list $N$ of
available names has size $W+3$.

Suppose there are **three disjoint active triples** $A,B,C$ and
an active four-set disjoint from at least one of them. Then there
is a partition of $N$ into five sets $R_i$ of sizes $w_i$ and
three further names $a,b,c$. Every active triple $D$ meets exactly
one of $A,B,C$ in at least two points. Call this its label,
denoted by the corresponding name. For all distinct $i,j\in T$,
$$
       M_{ij}(D):=\text{palette at }D+i+j
                 =R_i\cup R_j\cup\{\text{label of }D\}.
                                                         \tag{1}
$$

Consider ordered pairs of disjoint active triples. A move changes
one triple to another through an active four-set containing both
and avoiding the stationary triple. **No pair can reach its
reversal by these moves.**

We will use the result to
[fill a boundary on two names](five-bridges.md#theorem).
All the hypotheses concern one local family. No order on $U$ or
upper bound on its size is needed.

## A color on three copies of the pairs

For each name $z$ consider its three graphs on $T$, consisting of
the pairs $ij$ with $z\in M_{ij}$ on $A,B,C$ respectively. Edges
from different graphs must intersect. Write $s$ for the largest
of the three sizes.

* The sum of the sizes is at most twelve. Equality requires the
  same full star in all three graphs.
* If $s\ge5$ the sum is at most ten. Equality here requires
  $(10,0,0)$ in some order.

Here are the details. The pairs meeting two disjoint edges are
the four edges across the corresponding two pairs. Only the two
original edges meet all four across. Hence two graphs of size
four have to be intersecting, and therefore stars at the same
point. This gives the first assertion when $s\le4$. Any three
distinct edges have at most four common hitting pairs, by taking
two disjoint edges or considering a triangle or a three-edge
star. Two distinct edges have at most five common hitting pairs,
and one edge has seven. Thus when $s=5$ both other sizes are
at most two, when $s=6,7$ at most one, and above that zero.

On each triple the sum of the sizes over all names is
$4W+10=4|N|-2$. The total shortfall from twelve per name is
therefore **six**.

We also need that on a single triple the graphs cannot all be
subsets of stars. Otherwise assign each name to one such center,
arbitrarily for an empty graph. Subtract $w_i$ from the number
assigned to $i$, giving integers $t_i$ summing to three. They
satisfy $t_i+t_j\ge1$ for every pair, impossible. If the least
is nonpositive the sum is at least four, and otherwise at least
five.

## Using one disjoint four-set

Say $X$ is an active four-set disjoint from $A$. For each $z$
let $m_z$ be its graph size at $A$ and $r_z$ the number of
palettes at $X+i$ containing $z$. Every such $i$ belongs to
all edges of that graph. If $m_z\le4$ then $m_z+r_z\le5$,
with equality only for an empty graph or a full star. Yet
$$
               \sum_z(m_z+r_z)=4W+10+W+5=5|N|.
$$
Consequently some graph has at least five edges.

If all graphs have at most five edges, each name reaching five
costs at least three of the six units of shortfall. At most two
names do so, each in only one graph. Pick a triple on which no
name reaches five. Every name reaching five elsewhere has at
most two edges here. Since the shortfall from four per name on
this triple is two, exactly one name reaches five anywhere.
On **both** other triples this name has two edges and all other
names have four. The two edges intersect since at least five
pairs meet both. Each other name gives a full star by the
two-graph observation above. This is impossible on one triple.

Thus some name has size at least six on one triple, leaving at
most one on each of the others. Each of these other triples now
needs a name of size at least five to reach $4|N|-2$. The three
names are distinct. They use all six units, forcing $(10,0,0)$
for each, with every remaining name a common full star. If $R_i$
collects the stars at $i$, then $|R_i|+|R_j|=w_i+w_j$ for every
pair, giving $|R_i|=w_i$. This proves (1) on the original triples.

## Pairs that exclude one label

For each active pair $F$ let $K_{ij}(F)$ be the complement in
$N$ of the palette at $F\cup(T\setminus\{i,j\})$. It has size
$w_i+w_j+2$ and contains $M_{ij}(D)$ whenever $D$ is an active
triple avoiding $F$.

For $F\subset A$ it must be $R_i\cup R_j\cup\{b,c\}$ by using
$B,C$, and similarly for the other groups. So a triple meeting
$A$ in at most one point cannot use $a$ and has its entry
contained in $R_i\cup R_j\cup\{b,c\}$. Applying all three tests
gives the majority assertion and (1). Disjoint active triples
have different labels. For **every** active pair $F$, the active
triples avoiding it represent at most two labels, by the size of
$K_{ij}(F)$.

## Two fixed pairs

For the path assertion consider only triples that occur in
active four-sets. A path to the reversal would use only such
triples, since each of the two positions must change at some
time. The four triples in an active four-set all have a majority
group. Thus the four-set is of one of two forms.

1. It contains all of one group and one more point.
2. It uses two points from each of two groups. Call it a crossing
   between them.

Indeed with at most two from each group, a pair and two other
points outside the pair's group must have those two in the same
other group, by deleting one member of the pair.

A move changing label must use a crossing. If any one kind of
crossing is absent, linearly order the three labels so all
available crossings are between consecutive labels. Two
distinct labels cannot reverse their order by the moves. Hence
assume all three kinds are present.

We claim that for at least two groups, say $A,B$, there is a fixed
pair in the group contained in every triple of that label occurring
in active four-sets. The following arguments repeatedly use the
test that an active pair cannot miss triples of all three labels.

### When an entire group occurs

Suppose $A+z$ is active. There is no active $B+u$.
Indeed choose an $AB$ crossing and take a pair $xy$ across it,
$x\in A$, $y\in B$, with $y\ne z$, $x\ne u$. The pair misses
$(A-x)+z,(B-y)+u,C$. Similarly no $C+u$ is active.

Compare any $AB$ crossing with any $BC$ crossing. Every $B$ point
$y$ of the first other than $z$ occurs in the second. Otherwise
take any $A$ point $x$ of the first. The pair $xy$ misses
$(A-x)+z$, a triple of label $b$ in the second, and $C$.
If $z\in B$ then $z$ too belongs to every $BC$ crossing. Otherwise
take an $AC$ crossing and its omitted point $x\in A$. The active
pair $xz$ misses a triple of label $a$ in that $AC$ crossing, one
of label $b$ in the $BC$ crossing omitting $z$, and $C$.
Thus the two $B$ points are fixed. The same holds for $C$.

### When there are only crossings

In any choice of an $AB$, a $BC$ and a $CA$ crossing, the two
pairs used at a group can differ at **at most one group**.
For example if they differ at $A$ and at $B$, take an $A$
point $x$ of the $AB$ crossing absent from the $AC$ crossing
and a $B$ point $y$ absent from the $BC$ crossing. The pair
$xy$ misses an $a$ triple and a $b$ triple in the latter two
crossings, and misses $C$.

Also any two $AB$ crossings agree in their $A$ pair or their
$B$ pair. Otherwise take $x,y$ in the first crossing missing
from the second and argue as before with both triples in the
second crossing. Consequently one of the two coordinates is
fixed throughout the $AB$ crossings. Indeed two choices differing
in the first coordinate force every other choice to have their
common second coordinate.

If $A$ and $B$ could each have a mismatch, assume by symmetry
the $A$ pair is fixed among the $AB$ crossings. Choose an $AC$
crossing mismatching this pair. Choose the $AB$ and $BC$ crossings
to realize the mismatch at $B$. This contradicts the first
observation. So at most one group ever has a mismatch, proving
the claim.

## No reversal

Write $P,Q$ for the fixed pairs in $A,B$. At an $AB$ crossing
the moving triple consists of $P$ with a point of $Q$, or $Q$
with a point of $P$. Every active four-set containing that
triple is the same $P\cup Q$. Indeed the alternative of a full
group would give triples of its label missing the fixed pair.
At the crossing the other position has label $c$. Keep track
of the two positions separately. A move of the first of these
positions stays within $P\cup Q$ by uniqueness of the four-set,
so the new triple still meets both $P$ and $Q$. A move of the
other position must keep label $c$. Indeed either other label
would require the whole of $P$ or $Q$ in the new triple, which
must avoid its partner. This invariant holds in both directions
from the crossing. Hence a path using this crossing cannot reverse.
A path avoiding it preserves the order $a,c,b$ of its labels.
This proves the theorem.

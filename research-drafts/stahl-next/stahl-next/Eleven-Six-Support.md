# Six-point structure at 360 sites on eleven points

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Theorem

On eleven points let $A,B$ be two intersecting families of
five-sets. Suppose they are disjoint as lists and cover at least
**360** sites. Then one of them is contained in a family of the
following form, with at most two members missing.

Choose a six-set $U$, write $W$ for the five remaining points,
and choose exactly one triple of $U$ from each complementary
pair. Write $\pi$ for the ten chosen triples. Take
$$
 \mathcal M(U,\pi)=
 \{X:|X\cap U|\ge4\}\ \cup\ \{X:X\cap U\in\pi\}.
$$
This family has $81+100=181$ members and intersecting traces
on $U$. It includes as a special case the majority on a
five-set, by choosing all triples avoiding one point of $U$.

This covers the first three possible levels of losses starting
with the [eleven-point minimum of 100](Eleven-Sharp.md#theorem).
The [full equality classification](Eleven-Inverse.md#the-classification)
at 362 sites gives more information there.

### Consequence at twelve points

In three intersecting families of five-sets on twelve points,
if any two cover at least 360 sites off some point $z$, at least
**90** sites are missed overall. Resolve overlaps between those
two colors arbitrarily, preserving their whole union. On the
eleven points off $z$ the theorem gives a color contained in
$\mathcal M(U,\pi)$ with at most two members missing.

Every $z+Q$ outside the same trace rule has at least three
disjoint members of $\mathcal M(U,\pi)$ off $z$. If $Q$ uses
at most two points of $U$, take four unused points of $U$
and one unused point of $W$. This gives at least three choices
in each case. If $Q$ uses an unchosen triple of $U$, take the
complementary triple and any two of the four unused points of
$W$. Thus the color remains supported on $U$ in the sense of
the [seven-point theorem](Seven-Point-Traces.md#the-result),
proving the claim.

In particular, for $m\le89$ total misses and $h_z$ misses
through $z$, every color needs at least
$$
                  462-359-(m-h_z)\ \ge\ 14+h_z
$$
sites exclusive to it off $z$. This holds for **every** point
and requires no transversal hypothesis.

## The starting structure after shifting

Apply [opposite shifts](Opposite-Shifts.md#opposite-shifts)
on all eleven points. Two disjoint lists remain disjoint. On
a transposed fiber with both colors, the singleton choices
stay on opposite sites. The sizes and the total coverage
are preserved.

For a shifted color take $U$ to be its first six points.
Failure of containment in any $\mathcal M(U,\pi)$ has eleven
possible witnesses, indexing points in that color's order
from one.

* If some member uses at most two points of $U$, then the
  family contains $\{1,2,7,8,9\}$ by shifting.
* Otherwise some complementary pair of triples of $U$
  occurs on both sides, and both triples extended by
  $\{7,8\}$ belong to the family.

The [checker](eleven_six_support.cpp) excludes simultaneous
witnesses in the two colors for coverage at least 360.
For each of the 121 pairs use the
[shift graph](Seven-Point-Traces.md#a-graph-for-an-arbitrary-two-color-residual-problem).
All descendants of the witnesses would be covered, say $c$
distinct sites. Delete both copies of these sites, together
with the same-color conflicts of the witnesses. Any other
covered sites would give an independent set of size at least
$360-c$ in the remaining graph. As in the
[pair inverse calculation](Pair-Inverse.md#the-shifted-calculation),
the deletions preserve the invariant for branching. The
graph excludes each such independent set.

## Two units of loss and ten pair rows

Suppose now that $A\subseteq\mathcal M=\mathcal M(U,\pi)$
with no shifting assumption. Let
$$
 r=|\mathcal M-(A\cup B)|,\qquad
 \delta=181-|B-\mathcal M|.
$$
Thus $r+\delta\le2$. We prove $\delta\ge0$, bound the number
of members of $\mathcal M$ absent from $A$, and identify
the places where $B$ can deviate from the majority on $W$.

There are 181 sites with at most two points of $U$. Let
$\ell$ count the ones using at most one point of $U$ and
absent from $B$. For each pair $P$ of $W$ form two lists
$$
\begin{aligned}
 L_P&=\{Q\in\textstyle\binom U2:(W-P)+Q\notin B\},\\
 D_P&=\{S\in\pi:P+(U-S)\in B\}.
\end{aligned}
$$
Every triple of $D_P$ is a triangle in the graph $L_P$, since
disjointness forbids all three corresponding sites in $B$.
The members of $B-\mathcal M$ using exactly three points
of $U$ are counted by the $D_P$. Thus
$$
               \delta=\ell+\sum_P (|L_P|-|D_P|).
$$

On six points a graph with at most twelve edges has at most
as many triangles as edges. Positive equality requires the ten
edges of a complete graph on five points. This small fact is
checked by `triangles` on all edge masks with at most twelve
bits. For more than twelve edges use $|D_P|\le10$. Thus each
summand is nonnegative, and in fact $|L_P|\le12$ by the
budget of two.

Any member of $B$ with outside pair $P$ and three points of
$U$, including a member inside $\mathcal M$, forces its
complementary triple in $U$ to be a triangle of $L_P$.
Consequently the members of $B\cap\mathcal M$ using three
points of $U$ number at most $\sum_P(|L_P|-|D_P|)$.
A member using four points of $U$ forces two omissions
counted by $\ell$, by taking its four unused points of $W$
and either unused point of $U$. Different such members
force different pairs of omissions, so at most one can occur.
A member using five points of $U$ forces at least six of
these omissions and is impossible. Hence
$$
               |\mathcal M-A|=r+|B\cap\mathcal M|
                            \le r+\delta\le2.                 \tag{1}
$$

When $\pi$ does not consist of all triples on some five-set,
each nonempty $L_P$ contributes at least one to $\delta$.
Indeed positive equality in the triangle test would require
all ten triples on that five-set in $\pi$. Call a pair $P$
of $W$ good if $L_P$ is empty and no site of
$\mathcal M-(A\cup B)$ has $W$-part $P$. At most
$r+\delta\le2$ pairs fail to be good in this case. For a
good $P$ all $(W-P)+Q$ for pairs $Q$ of $U$ belong to $B$,
no $P+S$ with a triple $S$ of $U$ can belong to $B$, and
all $P+S$ with $S\in\pi$ belong to $A$.

## Reversing one shift

We prove that if $A$ has the stated containment after one
shift then the same color still has such a containment before
the shift. The supporting six-set and the chosen triples can
change. Estimate (1) applies anew at every step.

For a color occupying a single site in a transposed fiber,
call the site with the transposed point deleted its trace.
Disjoint singleton traces of the same color had to use the
same transposed point before the shift. At a trace occupied
singly by each color the two choices had to be opposite,
by disjointness of the lists. A fiber where both sites are
in $\mathcal M$ imposes no restriction on reversing the
choice in $A$.

We use the fact that the bipartite disjointness graph on
two copies of the pairs of a five-set remains connected
after deleting at most two vertices in total. The routine
`connected` traverses the graph for all 190 deletions of
two vertices. Adding vertices back preserves connectivity
since every original degree is three.

### A majority on five points

Suppose $\mathcal M$ is a majority on a five-set $T$.
Only a swap of $t\in T$ with $u\notin T$ needs checking.
The singleton traces of the majority are $P+Q$ with $P$
a pair of $T-\{t\}$ and $Q$ a pair outside $T\cup\{u\}$.
At most two of them are absent from $A$. For each complementary
pair $P,P'$ on the four-set, the surviving traces are connected
by the disjointness fact, using the five remaining points.
Thus the predecessor makes one choice between $t,u$ for each
of the three complementary pairs.

Take $T\cup\{u\}$ for the new supporting set. Choose all four
triples in $T-\{t\}$. For each complementary pair $P,P'$
choose both triples obtained by adjoining its selected point
to $P,P'$. This selects one triple from every complementary
pair on the six-set and gives the required containment.
Indeed the only sites with exactly three points of the new
support that can change eligibility are precisely the
singleton fibers just considered.

### The other six-point families

Now assume $\pi$ does not consist of all triples on a five-set.
A transposition within $W$ preserves containment automatically.
For a swap $u,v$ within $U$, consider a pair $Q$ of
$U-\{u,v\}$ such that $u+Q$ is chosen and $v+Q$ is not.
The complementary pair $Q'$ in that four-set has the same
property by complementary choice. The singleton traces
$Q+P,Q'+P$ with pairs $P$ of $W$ are connected after
the at most two deletions in (1). Thus the predecessor uses
one choice between $u,v$ throughout this group. The same
holds with $u,v$ interchanged, so the predecessor is contained
in a family obtained by changing the chosen triples
group by group.

It remains to swap $u\in U$ with $t\in W$. Put
$Y=U-\{u\}$ and $Z=W-\{t\}$. For each pair $Q$ of $Y$
with $u+Q\in\pi$, put $S=Y-Q$. The singleton traces of
$\mathcal M$ are exactly the following groups, each using
$u$ in the model.
$$
         P+Q\quad(P\in\textstyle\binom Z2),\qquad
         p+S\quad(p\in Z).
$$
Within one group disjointness joins the trace for $P$ to
the traces for the two points outside $P$ in $Z$. This is
the complete graph on four vertices with each edge subdivided
once. Deleting at most two vertices leaves it connected except
possibly for one isolated subdividing vertex when both its
endpoints were deleted. Indeed deleting two subdividing
vertices removes just two edges of the original complete graph.
Deleting one original vertex and one subdividing vertex leaves
a triangle with at most one edge removed and the surviving
pendant edges. Deleting two original vertices gives precisely
the indicated exception.

Choose a complementary pair $P_0,P_1$ of pairs of $Z$ both
good. This is possible because at most two pairs fail and
there are three disjoint choices of complementary pairs.
In $B$ all traces $P_i+Q$ with $i=0,1$ and **every** pair
$Q$ of $Y$ occur singly, using $t$. Indeed their $W$-part
is $W-P_{1-i}$, and the alternative with $u$ is excluded
by goodness of $P_i$. The disjointness graph on these traces
is connected by the five-point fact. At every $Q$ indexing
a displayed group both traces occur also in $A$ by goodness.
Their choices in $A$ before the shift are therefore all tied
together, across all groups.

If two original vertices $p+S$ of a displayed group are
absent from $A$, they account for two missing sites using
four points of $U$. Both must be absent from the union,
since covering even one in $B$ costs two units of $\ell$,
leaving no room for another omission by (1) and the bound
of one such member in $B$. Thus $r=2,\delta=0$ and every
pair of $W$ is good. An isolated trace for $P$ in this group
is now tied to the trace for its complementary pair by the
same argument in $B$. The latter trace is in the connected
part of the group.

We have tied all surviving singleton choices in $A$ to
each other. Hence the predecessor is contained in the
original model or its image under the transposition.
This completes the reversal and the proof.

## Replay

Run the [checker](eleven_six_support.cpp) from this directory
with GCC and assertions enabled.

```sh
leancap-run g++ -std=c++17 -O3 -march=native eleven_six_support.cpp -o /tmp/eleven_six_support
leancap-run /tmp/eleven_six_support
```

The replay returned

```text
shifted exclusions 121, nodes 143
triangle and connectivity checks passed
```

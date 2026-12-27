# More than half the rows in a single column

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Defect columns](Defect-Columns.md#result) ·
[Two defects at a low vertex](Defect-Fans.md#two-defects-to-the-low-vertex) ·
[Component tree](Local-Deficit.md#the-component-tree)

## Result

Suppose $W+3$ names suffice on $KG(2n,n-1)$ for demands
$1+e(C)$ with nonnegative integral weights of sum $W$.
Equalize the weights to $s$ by adding stars. Take any
complementary monotone extension $P$. Suppose on the middle
layer that Hamming and Johnson distances satisfy
$$
            D(X,Y)\ge 2s d(X,Y)-1\qquad (d(X,Y)\le2).           \tag{1}
$$

**At a high vertex, more than half the rows have a defect
in one and the same column.** In other words there are an
$n$-set $X$ with $sn+2$ names and a $k\notin X$ such that
$$
           D(X,X-a+k)=2s-1\quad\text{for more than }n/2
                     \text{ choices of }a\in X .
$$
At the complementary low vertex the defects remove the same
point. The deficits are identical before equalizing, relative
to the two exchanged weights.

In fact we prove that at least one of these occurs.

1. At some high vertex at most one row is regular.
2. For an $(n-1)$-set $A$ and distinct $i,j$ outside it,
   $A+i,A+j$ are high, the rows removing $i,j$ respectively
   are both irregular, and **no** $a\in A$ is a regular row
   at both vertices.

A row is regular when no step removing its point is a defect.
In the second case the counts of irregular rows sum to at
least $n+1$. At each vertex two disjoint exchanges cannot both
be defects, by (1). Thus defects in more than one row are
all in one column. We may use $n\ge7$ by
[strict localization](Strict-Half.md#strict-localization).

Assume neither alternative holds. We use the
[offset calculation](Defect-Fans.md#the-offsets). High and
low vertices have $sn+2$ and $sn+1$ names, respectively.
Same types have distance $2s$ on an edge, opposite types
have distance $2s+1$ (full) or $2s-1$ (defect). Disjoint
exchanges at one vertex with one a defect have **disjoint
changes** by (1). At high $X$, the gains on adding $k$
lie in
$$
                      G_k(X)=P(X+k)\setminus P(X).
$$
These lists have size $s$ since each is exhausted in a
regular row. The losses on removing $a$ lie in one list
of size at most $s+1$. Dually each low vertex has a loss
list of size $s$ on each departure, used on all nondefective
steps there. We abbreviate a vertex by its palette inside
set operations on names.

## What two defects force

Suppose two or more defects at high $X$ add $k$. Write
$Y_i=X-i+k$ for the low entries giving the defects. The
gains $Y_i\setminus X$ are identical, of size $s-1$, and
the loss sets $E_i=X\setminus Y_i$ are disjoint, of
size $s$. This is the complement of the
[two-defect calculation](Defect-Fans.md#two-defects-to-the-low-vertex).
For clarity, take two such entries. At low $Y_i$, the step
removing the other departure $h$ to reach $Y_h$ is a flat
step. Its loss list is used also on a step disjoint from
$Y_i\to X$, by choosing another arrival. Therefore
$(Y_i\setminus Y_h)\cap(Y_i\setminus X)$ is empty. This
gives equality of the gains by size, and the distance $2s$
then gives disjoint losses.

**Every other entry in column $k$ is high.** If $X-a+k$
were low and its step full, the step would lose $s+1$
names and gain exactly one more name than the defects.
Since its distance to each $Y_i$ is $2s$, its losses would
meet each $E_i$ in one name. But any other arrival in row
$a$ is disjoint as an exchange from both defects. Its
losses avoid both $E_i$ and use at least $s$ of the same
$s+1$ places, impossible.

For a fixed lower set $A$ write its extensions as $A+i$.
We will use three consequences.

* If a low extension $Y=A+k$ has defects to two high
  extensions, **every** high extension has a defect to $Y$,
  by the complementary form of the preceding assertion.
  Call such a low extension shared. If it has exactly one
  defect among the extensions, call that defect private in
  this row.
* Two high extensions $X=A+i,T=A+j$ joined by defects to
  a shared $Y$ have the same gain list on $k$, disjoint
  from both $X$ and $T$.
* There is at most one shared low extension.

Here are details for the last two facts. The sets
$E_X=X\setminus Y,E_T=T\setminus Y$ of size $s$ are
disjoint and
$$
           F=Y\setminus X=Y\setminus T,\qquad |F|=s-1
$$
by the two-defect calculation at the complementary vertex.
Take $a\in A$ regular at both $X,T$, possible by exclusion
of alternative 2. Put
$$
        R=A-a+i+j,\quad U=A-a+i+k,\quad V=A-a+j+k.
$$
$R$ contains both $E_X,E_T$ by the disjoint changes test
at $X,T$. The steps from $Y$ to $U,V$ are each disjoint
from one of its two defects. Thus both use the same loss
list $L$ of size $s$.

The gain list on $k$ at $X$ adds one name $c$ to $F$,
and $U$ contains $c$. This name is outside $X,Y,T$ since
$Y\to U$ cannot gain any of $E_T$. Likewise the extra
name at $T$ is in $V$ and outside $X,Y,T$. The upper
palette on $A-a+i+j+k$ contains $R,U,V$ and so contains
$(Y\setminus L)\sqcup E_X\sqcup E_T$, already $sn+s+1$
names. Its capacity is $sn+s+2$, so the extra names
coincide. Finally $Y$ contains $X\cap T$, of size $sn-s+2$.
Two such low extensions would have to intersect in just
$sn-s+1$ names, proving uniqueness.

## At most one source of overlaps

At high $X$ put $X_a^j=X-a+j$ and abbreviate $G_j(X)$
to $G_j$. When two gain lists meet they meet in one name
and can be ordered $j,k$ so that in **every regular row**
$a$, the entry $X_a^j$ is high and $X_a^k$ low, with a
defect between them. Indeed the
[overlap proof](Corrected-Absence.md#how-a-repeated-gain-pays-for-a-name)
uses only two regular rows, their capacities and (1).
In brief, identical full losses rule out two low entries
there. Two high entries in different rows of the two columns
violate (1), forcing the orientation. The losses differ by
one name, so the gain overlap has size one and the entries
are joined by a defect.

Write $j\to k$ for this directed overlap, calling $j$ a
source and $k$ a target. The same high and low types occur
in **any** row where both steps are nondefective, by
comparison with a different regular row. The low column $k$
has no high entry even outside the regular rows, by (1)
with a high entry in column $j$ at a different regular row.

Thus a column with defects in two rows cannot be a target,
by [the column rule](#what-two-defects-force). The defect
between the two entries in a regular row is private, since
the original $X$ is a high extension with a full step to
the low entry. This gives at most one source for each target.
Conversely a private defect between $X_a^j$ high and
$X_a^k$ low always gives $j\to k$. Both steps from $X$
are nondefective, the losses differ by one and the gains
must meet.

Suppose $j\to k$ and $l\to t$ with $j\ne l$. The four
columns are distinct and there is no overlap between lists
from different pairs. At a regular row $a$, put
$H=X_a^j,T=X_a^l$. The gain lists at $H$ on $l,t$ are
still $G_l,G_t$. Indeed the steps from $H$ to
$X_a^l,X_a^t$ are nondefective by privacy, and the gains
already include the indicated $s$ names. Likewise at $T$
the lists on $j,k$ are unchanged. At $H,T$ the rows
removing $j,l$ respectively are irregular. By exclusion of
alternative 2 choose $b\in X-a$ regular at both. At
$X-a-b+j+l$ the two preserved overlaps give defects
exchanging $l,t$ and $j,k$. This contradicts (1).

Thus there is at most one source $j$ at $X$, with a set
$K$ of targets. If a source exists, in **every** regular row the high
entry in column $j$ has private defects to all low entries
in $K$. Other columns may also have high entries.

## The graph of high vertices

Fix a lower set $A$ with at least two high extensions.
Only one high extension at most can have a private defect
in this row. Indeed if $X=A+i,T=A+j$ have private defects
to $A+k,A+l$ respectively, then $j\to l$ at $X$ and
$i\to k$ at $T$. The common regular row $a\in A$ gives
two disjoint defects at $A-a+i+j$ as in the
[one-defect-per-column proof](Defect-Columns.md#at-most-one-irregular-high-extension).

For high neighbors direct the edge $X\to T$ when $X$
has no private defect in their common row. Every edge has
at least one direction. A reversible edge carries both.

We record three facts about this graph.

1. The sets
   $$
                    U(X)=\bigcup_{t\notin X}P(X+t)
   $$
   are nondecreasing along arrows. Indeed put $X=A+i,T=A+j$.
   Both $P(X)$ and every $P(A+t)$ occur inside $U(T)$. For
   a nondefective step from $X$ to $A+t$ their union gives
   $P(X+t)$. For a defect its low end must be shared, so
   the entire gain list at $X$ occurs at $T$.
2. On a **one-way** edge $X\to T$ in this notation the
   source at $X$ is $j$. Indeed the private defect of $T$
   gives the overlap. Conversely if $j$ is a source then
   for *every* regular $a$ there is a one-way edge from
   $X$ to $X_a^j$. Every private defect of $T$ in this
   common row gives a target at $X$.
3. On a reversible edge the directed overlaps, as pairs
   of actual points, are identical at the two ends.

For the last fact, first the list $G_j(X)=T\setminus X$
cannot participate in an overlap. A source pointing to $j$
is impossible since $T$ is high. If $j$ points to $k$
then $A+k$ is low.
If the step to it from $X$ is
full, $T$ has a private defect, impossible. If defective,
the low extension is shared and the common gain list on $k$
is disjoint from $T$, again impossible. Similarly $G_i(T)$
cannot participate. For every $k\notin A+i+j$ we have
$G_k(X)=G_k(T)$. For a shared low extension this was proved
above. Otherwise both steps to $A+k$ are nondefective and
its $s$ gains from $X$ are disjoint from $T\setminus X$,
so they give exactly the gains from $T$. Thus all overlaps
persist. Their orientations agree, since at most one of
the two extensions of $A$ in an overlap can be shared.
A high entry identifies the source. If both are low,
the step from $X$ to the source column must be defective.
Indeed suppose the source step is full. The target step
must be defective since two full low entries with overlapping
gains are impossible. Compare the full source step with the
full target step in a different, regular row. Their losses
are disjoint by (1) since they share a gain. The losses on
the defective step are a subset of the source losses, hence
also disjoint from the regular target losses. The two low
target entries would then differ on $2s+1$ losses and one
gain, impossible. Thus the shared low is the source for
both $X,T$.

## Successors of a class

In a connected high component contract the reversible edges,
calling the resulting vertices classes. Within a class $C$
all overlaps are the same. If there are none it has no
outgoing one-way arrows. Otherwise fix the common source
$j$ and targets $K$. Every member of $C$ omits $j$, and
every one-way arrow out of its members adds $j$. Thus no
such arrow stays in $C$.

Let $S_C$ consist of the actual high vertices reached by
these one-way arrows from members of $C$. Every member
$T$ of $S_C$ has a private defect removing $j$ and adding
some $k\in K$. If $T=X-a+j$ on such an arrow, it in fact
has these defects for **all** $k\in K$. Indeed at $X$ the
entry $X-a+k$ is low. Its step from $X$ cannot be defective,
since then it would be shared and its gain list disjoint
from $T$, contrary to the overlap. Hence the steps to both
entries are nondefective and the defect between them is
private.

**The induced graph on $S_C$ is connected.** The successors
of one vertex form a clique because they all add $j$.
Consider a reversible edge between $X=A+i$ and $H=A+h$
in $C$. If $A+j$ is high, it is a common successor.
Indeed for $k\in K$ the low $A+k$ cannot be shared since
its gain list would be disjoint from $A+j$. Thus the
overlap gives a private defect there. If $A+j$ is low,
it must be shared by the preceding orientation argument
applied to $j,k$. Both $X,H$ then have irregular rows
on $A$. Choose $a\in A$ regular at both. Their successors
$X-a+j,H-a+j$ are adjacent, proving connectivity.

If $|K|\ge2$, every vertex in $S_C$ has defects removing
$j$ with distinct arrivals, so all its other rows are regular.
Every edge within $S_C$ preserves $j$ and is therefore
reversible. All successors of $C$ are in one class.

Suppose $K=\{k\}$. On a one-way edge $T\to V$ inside
$S_C$, the vertex $V$ has a private defect in the row
of this edge. It also has a defect removing $j$ and
adding $k$. These departures differ since both vertices
contain $j$. Thus both defects add $k$ and there are no
defects at $V$ adding anything else. It follows that

* $k$ is a target at $T$ and is **not** a target at $V$,
  by the rule for repeated arrivals,
* $k$ is the **only** target at $T$, since every target
  gives a defect at $V$ in the row of the arrow.

Consequently the vertices of $S_C$ where $k$ is not a
target can only be joined to one another by reversible
edges. We need the stronger statement that even separated
ones are in the same class.

## Shortening a path between successors

Take a counterexample to that stronger statement with the
shortest path, **over all classes $C$ with one target**.
We may write the path in $S_C$ as
$$
                  V_0,T_1,\ldots,T_m,V_1 ,
$$
where $m\ge1$, the ends have no target $k$ and all interior
vertices do have target $k$. Otherwise split at an interior
vertex without that target. The first and last edges point
outward, because different target sets preclude reversibility.
All interior edges are reversible. So the $T_i$ belong to one
class $B$, with some source $b$ and only target $k$.

Every $T_i$ has a defect removing $j$ and adding $k$.
Since $k$ is a target there, it cannot have a second defect
in this column. Thus all its defects remove $j$. Every
interior edge $T_iT_{i+1}$ retains $j$, so its common row
is regular at both ends. In that row the two ends have the
**same successor**, obtained by adding $b$ to the common
lower set.

These $m-1$ common successors, in order, form a walk with
$V_0$ prepended and $V_1$ appended in $S_B$. Indeed each
successive pair consists of two successors of one $T_i$,
so is adjacent or equal, including when $m=1$. Delete
repetitions. The ends still have no target $k$ and belong
to different classes. The new walk has length at most $m$,
contradicting minimality.

## A common terminal value

The directed graph of classes, with a loop allowed at every
class, has the diamond property. Any two successors have
a common successor in one more step.
Indeed for distinct
nontrivial successors we only need the case $K=\{k\}$.
In the connected graph on $S_C$ all vertices without target
$k$ are in a single class by the shortening argument. Any
other class represented in $S_C$ has an arrow to that one.
Indeed follow a path inside $S_C$ to a vertex without
target $k$ and take the first edge leaving the chosen
class. It points to a vertex without target $k$. If all vertices
have target $k$ there is only one class. The case where one
of the original arrows is a loop is immediate.

It follows that any two directed walks from one class can
be continued to meet. Fill the rectangle with the walks as
two adjacent sides, applying the diamond property at each
unit square. Thus in this finite graph each class reaches
a unique terminal strongly connected component. Adjacent
classes have the same terminal component, so it is common
to the entire connected high component.

The sets $U$ are nondecreasing on arrows and hence constant
on that terminal component. Their terminal value contains
every name present anywhere in the closed neighborhood of
the high component. But its size is at most
$sn+2+ns$, leaving at least one name absent there. The
same name is present throughout the closed neighborhood
of the complementary low component. Applying this to the
adjacent complementary components of the
[component tree](Local-Deficit.md#the-component-tree) is
impossible. This proves the result.

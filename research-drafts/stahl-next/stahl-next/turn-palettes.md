# A common palette on an exchange of triples

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Use the [active family on five marks](five-blocks.md#theorem). The
weights may be **arbitrary** nonnegative integers. With $W+3$
names, an ordered pair of disjoint active triples cannot reach
its reversal by changing one triple at a time through an active
four-set disjoint from the other.

We first show how to choose one palette per column along a
hypothetical exchange. The choice respects disjointness **between
columns**, even though the actual palettes only have to respect
it across two disjoint triples. This step works for an arbitrary
graph of incompatible columns.

## The general selection lemma

Let a family of active sets be closed under taking subsets.
For each vertex $I$ of a finite graph and each active triple $D$
give a set $M_I(D)$ of $d_I\ge1$ names. Suppose the following hold.

1. For every active pair $F$, all entries in column $I$ on
   triples avoiding $F$ are contained in a single list $K_I(F)$
   of size $d_I+1$.
2. For adjacent $I,J$ and disjoint active triples $D,E$,
   $M_I(D)$ and $M_J(E)$ are disjoint.

Suppose two disjoint active triples reach their reversal by the
moves in the theorem. Repeat the path with positions exchanged,
and continue periodically. Call a change of the moving position
a **turn**. A run between successive turns keeps one triple
fixed. Start at a turn and take one exchange period, up to that
same turn with the positions exchanged. It has an odd number $l$
of runs, since their moving positions alternate and are exchanged
by the period. Index the stationary triples $B_t$ cyclically
modulo $l$. In run $t$ the other position goes from $B_{t-1}$
to $B_{t+1}$. Thus consecutive triples are disjoint. At their
turn each of the two triples stands still on an adjoining run,
and belongs to a used four-set on the other run.

There are sets $P_I$ of size $d_I$, disjoint on adjacent
columns, with the following properties.

* Each name in $P_I$ occurs in column $I$ on some $B_t$.
* Each $M_I(B_t)$ differs from $P_I$ by at most one replacement.
  Whenever $M_I(B_{t-1})$ and $M_I(B_{t+1})$ both differ from
  $P_I$, they use the **same** extra name outside $P_I$.

The graph need not have any common bound on the $d_I$.

## A column with several lists

Use the [tree theorem](triple-lifts.md#theorem) separately in
each column. A used four-set where the four entries vary gives
one list of size $d_I+1$ by taking their union. Call a column
multiple if it has at least two distinct such lists. For now
fix a multiple column $I$. Take $P_I$ to be the common
$d_I$-subset of its lists.

Every triple in any used four-set has value contained in some
such list, by following one position around the doubled path.
On a constant four-set the value is unchanged and all four
entries are that value. Record zero for $P_I$ and otherwise
record the one extra name. The following facts apply also to
triples in the four-sets that are not visited on the path.

* Disjoint triples cannot have the same nonzero record $x$.
  Indeed take a varying step with list missing $x$. Both triples
  must meet its stationary triple in at least two points by the
  [pair test at that step](triple-lifts.md#intersections-of-lists).
* On any one run all nonzero records on the moving four-sets
  are the same, if there are any. All entries there fit the list
  for any pair of the stationary triple. If they vary, some
  four-set varies, since successive four-sets share a triple.
  The common list is then the list of that varying step.

Thus the replacement rule of the lemma holds in this column.
There is a turn where **both** triples have record zero. With
just two extra names $x,y$, avoiding $(0,0)$ would keep the
records at turns in
$$
                      (x,0),\ (x,y),\ (0,y)
$$
or in the three reversed states. One run cannot switch between
the two groups by the preceding rules. With at least three
extra names, every varying step has stationary record zero by
[intersection with all other lists](triple-lifts.md#intersections-of-lists).
Thus a run changing a record has stationary record zero and
cannot change between different nonzero records. In either
case exchange requires $(0,0)$.

## Two constant four-sets are impossible

In a multiple column there cannot be used four-sets $H_x,H_y$
on which all records are $x$ and $y$ respectively, with
$x,y$ distinct nonzero names.

Indeed, there is a varying step through some $X$ with stationary
triple of record zero. Starting at the turn with both records
zero, take the first varying step. For every pair $F\subset X$,
the list $K_I(F)$ contains $P_I$ from the stationary triple.
So it cannot contain both $x$ and $y$. Consequently $F$ lies
in $H_x$ or $H_y$, since otherwise there is a triple avoiding
it in each. Covering all pairs of $X$ this way requires $X$
to lie in one of the two four-sets. Indeed a point missing from
each, if distinct, gives an uncovered pair, and a point missing
from both does so as well. This contradicts variation on $X$.

For any column $J$, let $A_J$ be the names common to the two
entries on **some** turn, taking the union over turns. We have
proved $P_I\subseteq A_I$ for a multiple column. We claim that
$$
                P_I\cap A_J=\varnothing \quad (J\sim I).       \tag{1}
$$
If a name of $P_I$ occurs in both $J$ entries at a turn, take
the two four-sets used immediately before and after the turn.
Each avoids one of those two triples. Hence **every** entry in
column $I$ on either four-set omits the name and has nonzero
record. On each four-set that record is constant by the run
rule. Their records are distinct because they include the two
disjoint triples at the turn. This gives the forbidden $H_x,H_y$.

## Choosing the remaining columns

Every other column $J$ uses a set $S_J$ of at most $d_J+1$ names
on the $B_t$. Indeed there is at most one varying list, and
without variation the two positions have the same constant
value by exchange. When $|S_J|=d_J$, assign $P_J=S_J$. This
also satisfies $P_J\subseteq A_J$ and (1) by the edge rule.

Maintain these two properties on all assigned columns. If an
assigned $I$ has a name $z\in P_I\cap S_J$ for an unassigned
neighbor $J$, put
$$
                           P_J=S_J\setminus\{z\}.
$$
At a turn with $z$ common to both $I$ entries, both $J$ entries
must equal this set. Thus $P_J\subseteq A_J$. If some
$u\in P_J$ belonged to $A_H$ for $H\sim J$, then at the
corresponding turn both $J$ entries would be $S_J\setminus\{u\}$.
This puts $z$ in $A_J$, contrary to (1) for $I$. Hence (1) is
preserved. In particular neighboring assigned sets are disjoint.

Continue until no such pair remains. In each unassigned column
take $d_J$ names occurring on a strict majority of the $l$
stationary triples, counted with multiplicity. There are enough
since at most one name of $S_J$ can be missing at a majority.
Two neighboring majority choices are disjoint by shifting the
cycle one step. They already avoid all assigned neighbors by
the stopping rule. In all the single-list columns, any entry
different from the choice uses the unique name of $S_J$ outside
it. This finishes the lemma.

## Five marks and arbitrary weights

Take the graph on the ten marked pairs with disjointness as
adjacency. The entries at $D+I$ have sizes $d_{ij}=1+w_i+w_j$.
The [complementary site at a pair](five-blocks.md#pairs-that-exclude-one-label)
gives the lists of the lemma.

The disjoint sets $P_I$ on adjacent columns give the exact
configuration from [the count for a single tuple](five-majority.md#taking-a-majority).
That count uses only their sizes, disjointness and the $W+3$
available names. There is a triangle name, a group at each
mark of size $w_i$ on the triangle and $w_i+1$ at the other
two points $a,b$, and a single omission at $ab$. In particular
for $I\ne ab$ every name outside $P_I$ belongs to some $P_J$
with $J$ disjoint from $I$ and $J\ne ab$.

Suppose an entry differs from $P_I$ on such a column at some
$B_t$. More generally suppose that on
$$
                   B_t,B_{t+2},\ldots,B_{t+2(r-1)}
$$
all entries of $I$ differ from $P_I$. By the replacement rule
they use the same extra name. Choose a column $J\ne ab$ as
above containing that name in $P_J$. At the $r+1$ positions
$$
                   B_{t-1},B_{t+1},\ldots,B_{t+2r-1}
$$
all entries in $J$ must differ from $P_J$. Iterate from $r=1$
up to $r=l$. Since $l$ is odd the extra name now occurs on the
whole cycle in one column. The next chosen column cannot use
that name anywhere, contrary to its occurrence guaranteed by
the lemma.

Thus all nine columns other than $ab$ are fixed at the turns.
For a triangle point $i$ the fixed pairs avoiding $i$ use all
names except its group of size $w_i$. At a step with stationary
triple $B_t$ and moving four-set $X$, the site $X+i$ needs
$w_i+1$ names avoiding those entries. This contradiction proves
the theorem.

## Consequence for the two-name alternative

In the [coupled alternative](five-palettes.md#coupling-to-the-ordinary-coloring)
retain the [restriction on three disjoint triples](five-bridges.md#theorem).
One may additionally require in the four-set versus triple case
that **some triple $D\subset X$ lacks at least one of the two
names**, that is, $Y(D)\subsetneq C$. The five alternating
points and both conclusions on ordinary palettes are retained.

Use the [decisions and edges between signs](five-bridges.md#a-decision-on-each-triple).
For each two-name list $C$ where the three-disjoint-triple
argument does not apply, set the decision to one at every
triple with $Y(D)=C$. This only affects that one list, and
cannot affect a one-name check or a choice on a list where the
three-disjoint-triple argument applies.

For such a $C$, consider all size-seven faces with
$Y(X)=Y(B)=C$, $|X|=4$, $|B|=3$, for which every triple on
$X$ has both names. The only switches in their boundaries are
between two triples with both names, since every triple involved
has decision one. For **all** switches between two such triples
choose the edge between signs by components of the graph of
ordered disjoint active triples and moves through active
four-sets. Here $Y\subseteq C$ defines activity as before.
The theorem shows that reversed components are distinct. Assign
one of the two names to the first position and the other to
the second throughout a component, with reversed assignments
on its partner. Every switch in the boundary under consideration
then uses the same edge, since the triples on $X$ can be
exchanged with $B$ fixed. The boundary vanishes. Use arbitrary
allowed edges at all other switches for this $C$.

This removes all the stated faces before the
[addition of an ordinary name](five-palettes.md#a-boundary-from-each-direction).
The rest of the coupling is unchanged. The same refinement holds
without the coupling.

One can also run the argument with the lists
$Z(A)=O\setminus P(A)$ in place of $Y(A)$ throughout. Indeed
these grow with $A$ and contain the actual lists. The one-name
and two-name tests use only the containment of the actual
palettes in $L$ together with the indicated names. When either
side contains a five-set its ordinary name is still absent from
the opposite list. In this version the first alternative gives
$$
              P(X)=P(B)=O\setminus C,\qquad
              P(D)\supsetneq P(X)\quad\text{for some }D\subset X,
              \quad |D|=3.
$$
The second gives the same rainbow pair and the same $P$ as
before, with the lower bounds on $Y$ replaced by bounds on $Z$.
These are two separate applications of the alternative.

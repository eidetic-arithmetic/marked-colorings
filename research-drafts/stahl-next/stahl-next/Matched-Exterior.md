# Which exact matches can recur on the four-unit interval?

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Exterior steps](Exterior-Freezing.md) ·
[Short common lists](Alternating-Shortages.md)

## Result

In the [actual marked setting](Opposite-Slices.md#two-distances)
suppose $q+r=n$. Take a shortest four-unit interval
$X=IK,Y=JK$ with **all its common lists full**, oriented
with offsets one. Use its [four residual names](Three-Residual-Colors.md#the-lists-and-four-remaining-names)
$L,P,R,Q$, writing $P,Q$ for $P_0,Q_0$. The exterior
sets $K,V$ each have size $r$.

For an internal choice $x$ let $-x$ denote complementation
in $I\cup J$. Work on the band
$$
                          r\le |x\cap J|\le q-r .
$$
A state is the reading $H$ on the four names and the
set of erroneous names off those four, ignoring signs.
Say $x$ gives an exact match when the states of $xK,-xK$
agree. The exterior interval $xK,xV$ then has excess
three and length $r$.

* An exact match with all exterior common lists full
  is a **clean singleton**. If it belongs to $LP$,
  the two exterior gain extras at $xK,-xK$ are $R,Q$
  in some order, with the roles reversed for a singleton
  in $RQ$.
* Within distance two of such a match, every exact
  match of the same state has the **same two exterior
  arrays in the same order**. Within distance less than
  $r$ the same assertion holds up to order.
* Every other exact match has a short exterior list
  and is isolated among matches of its own state,
  meaning that it has no neighbor of that kind.
  A match with a static error forces every exterior
  row short or every exterior column short.

## The state and its exterior changes

The band argument of [residual entropy](Residual-Entropy.md#a-matched-cube-and-its-possible-errors)
applies because the initial four-unit lists are assumed
full and $p+1,q-p+1>n-q$ for $p=|x\cap J|$.
We need only its one-error bound at ordinary offsets.
At a match the exterior comparison already
puts **both** offsets in $\{0,1\}$ by the [two-block equations](Alternating-Shortages.md#two-blocks).
So there is at most one error on each side. It cannot
be on an internal list since that would reverse its
sign, giving offsets differing by two. Thus the
common state either is clean at an ordinary reading
(a singleton or a pair meeting both $LP$ and $RQ$),
or has a static error. In the latter case it has
reading $\varnothing$ with a surplus or $PQ$ with an
omission, by the [error table](Residual-Flags.md#error-sets-and-the-tests-at-opposite-faces)
and the offsets. Its offset is zero.

Write $\Omega$ for the $2sr+3$ names off the internal
lists. They all agree between $xK$ and $-xK$ and
are precisely those changing between $xK$ and $xV$.
Let $D_X,D_Y$ be the sets on which their common reading
differs from $X,Y$ respectively, still restricting to
$\Omega$. At a cell $i\in K,j\in V$ let $S$ denote the
changes at $xK$ or at $-xK$ on this exterior exchange.
They are confined to $\Omega$, with $|S|=2s+1$.
For $D=D_X,D_Y$ require
$$
          |D|+1-2|S\cap D|\le3,\qquad
          |D|+2-2|D\setminus S|\le3.                 \tag{1}
$$
Indeed on the other internal side the complementary
proper intermediate at exterior distance $r-1$ from
$K$ changes exactly $\Omega\setminus S$ from the same
reading on $\Omega$, an excess of two. Both distances
to each original endpoint are below $q$ by the band.
Thus every first cell must hit a three-set $D$, and
can never contain a whole two-set $D$.

## Full exterior lists

With all exterior common lists full the two first
arrays have the form
$$
      C_i\sqcup B_j\sqcup\{\alpha\},\qquad
      C_i\sqcup B_j\sqcup\{\beta\}
$$
with disjoint size-$s$ lists and two distinct extras
by [full-list rigidity](Signed-Intervals.md#rigidity-on-all-proper-intermediates).
The $C_i$ are losses and $B_j$ gains. The extras are
gains at offset zero, losses at offset one.

Suppose the match is a clean singleton $a\in LP$.
Each array must hit $\{a,R,Q\}$ in every cell by (1).
If the extra is neither $R$ nor $Q$, avoid the row
of $a$ and the at most two columns of $R,Q$, using
$r\ge3$. This contradicts (1), proving the statement
about extras.

Suppose the match is a clean pair $ab$ with $a\in LP$,
$b\in RQ$. Denote their respective mates by $a',b'$.
Here $D_X,D_Y$ are the pairs $\{b,a'\},\{a,b'\}$.
The common gain lists cover $sr$ of the $sr+1$
absent names in $\Omega$, so at least one of $a',b'$
is on a gain list. Its partner in the corresponding
two-set lies on some loss list or is an extra, since
the $sr+2$ present names are exactly the common
losses and the two extras. Choosing their cell would
cover that two-set, impossible.

## A static match

Assume some exterior row is full. At this offset
both loss lists in it have size $s$ and agree. No
loss name can occur in **every** row of either
array by off-row disjointness against the opposite
array. In fact any individual name occurs on fewer
than $r$ rows in each.

If the reading is empty with a static surplus $c$,
the sets to hit are $\{L,P,c\}$ and $\{R,Q,c\}$.
Choose a row avoiding $c$ on each side. Thus each
gain list on both sides must hit $LP$ and $RQ$.
For $LP$ no name can occur in gain lists on both
sides. Indeed it could then occur only in one common
column. In the other $r-1\ge2$ columns both sides
would need the remaining name, violating off-column
disjointness. Thus the two sides use different names
of $LP$ in every column, and likewise for $RQ$.

If the reading is $PQ$ with static omission $c$,
the sets to hit are $\{L,Q,c\}$ and $\{R,P,c\}$.
The only possible loss in either is the corresponding
member $Q,P$. By the row observation the gain list
of each column must therefore hit $\{L,c\}$ and
$\{R,c\}$ on each side. By the same two-name argument
each pair is split between the sides, so one side
has both $L,R$ exclusively in every column.

In either case some array has at least two exclusive
gain names in every column. Its gain lists have size
$s+1$, so all columns are short. This proves the
assertion, including exclusion of full exterior lists.

## Propagation

Two adjacent exact matches with the same state have
readings differing only on the two moving lists.
At any given exterior step the two new vertices still
differ there. Their distance is even since both steps
were full, and at most $2s+1$. Thus their change sets
are identical. So are those on the other side. Any
shortage would now give neighboring values four in
the **first** block at the new exterior choice, by
[the two-block equations](Alternating-Shortages.md#two-blocks).
This is impossible.

For the stronger assertion take two distinct positions
$x,y$ matching the same singleton $a\in LP$, with the
arrays full at $x$ and $d(x,y)<r$. At a fixed exterior
step write $A,B$ for the changes at $xK,-xK$ and
$C,D$ for those at $yK,-yK$. Each of $C,D$ is at
Hamming distance at most two from **both** $A,B$.
Indeed after the step the same-side distance is below
$r$ and the opposite-side distance is below $q$.
The respective excesses are precisely these Hamming
distances since the internal lists are exact. Both
bounds give at most two by parity.

Since $A,B$ have different gain sets, the loss set in
$C$ must be exactly their common loss set. Otherwise
its loss difference of at least two would force both
gain comparisons to agree. The same holds for $D$.
This applies in every row. Now as for the static match,
every gain column on each side at $y$ must hit $RQ$
by avoiding the row of $a$. Thus the sides at $y$
split $R,Q$ in some order throughout. For the comparison
with the array at $x$ using the other member of $RQ$
the two allowed differences are spent, so every other
gain agrees. This proves coincidence up to order.

At distance one the order was already determined.
At distance two a reversal would contradict the
[two-step obstruction](Exterior-Freezing.md#a-two-step-obstruction-for-exterior-changes)
by using any two neighboring exterior steps in a
common row. This proves the result.

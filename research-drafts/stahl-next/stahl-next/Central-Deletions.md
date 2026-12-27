# At the even boundary every middle reading is a single deletion or the reference

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Full four-unit interval](Full-Four-Interval.md) ·
[The odd boundary](Odd-Central-Ranks.md)

## Result

Suppose $q=2r$, $n=3r$ in a minimizing extension
in the [actual marked setting](Opposite-Slices.md#two-distances).
Take any full shortest four-unit interval with
endpoint offsets one, which exists by the
[full-interval theorem](Full-Four-Interval.md#result).
Write $X=IK,Y=JK$, keeping the notation
$L,P,R,Q$ for the four residual names, $N_i$
for the internal lists with union $U$, and
$V$ for the unused exterior.

At each middle choice $x$ with $r$ points each
in $I,J$, the reference palette at $xK$ uses
the natural internal lists, $PQ$ among the four
residual names and the common endpoint values
elsewhere. **Every palette here equals the
reference or deletes one name from it.** In
particular the only offsets are one and zero.

## Preliminary alternatives

Write $e=E(X,xK)$ and $f=E(Y,xK)$. Both are
at most three, and their sum is four plus twice
the number of changes outside the endpoint
difference. If $e=f=2$, comparison with the first
steps from both endpoints as in the
[odd middle ranks](Odd-Central-Ranks.md#the-two-middle-ranks)
gives clean $PQ$ or clean empty.

If $f=3$, $xK,Y$ have full common lists by
[the three-unit theorem](No-Short-Columns.md#result).
The first steps from $Y$ have their original
natural lists and extra $R$, so the common
lists are exactly the natural lists on
$I\cap x,J\setminus x$. Thus $xK$ has offset
zero and any step toward $Y$ loses the natural
departing list and gains the natural arriving
list plus the same extra, different from $R$.
There is a reversed statement for $e=3$.

The [one-error and leaf rules](Static-Exterior.md#result)
apply at this rank. Along with the offset calculation
above, they leave the following possibilities in
addition to the claimed references and deletions.

1. Clean $L$ or $R$, or clean empty.
2. Empty with a static surplus on a name absent
   at both endpoints.
3. Empty with a surplus $b\in N_i$ for some
   $i\notin x$.

A static surplus is impossible. Indeed $f=3$,
so a step towards $Y$ loses just its natural list,
keeping the surplus. But the two new distances
to $Y,X$ are $r-1,r+1$, giving combined excess
at most five since $r+1<q$. This allows no
static error.

## How a list surplus spreads

Suppose the third alternative holds, with
$i\in I$ up to symmetry. We say that this
choice carries $b$. We have $f=3$. The three
differences from $Y$ off the common lists of
this interval are $b,R,Q$. Thus every step toward
$Y$ gains $Q$ beyond its natural list. It gives
reading $Q$ with the same surplus $b$.

For any adjacent middle choice $z$ still omitting
$i$, we have the following rule.

* If the exchange was inside $I$, then $z$ carries
  $b$.
* If the exchange was inside $J$, then $z$ carries
  $b$ or an empty reading with a surplus on the
  departing $J$ list.

Indeed $x,z$ have a common neighbor one step
toward $Y$ from each. For an exchange inside $I$
use their common $I$ points and add any new $J$
point. For an exchange inside $J$ use the union of
their $J$ points and remove any $I$ point.
This neighbor reads $Q$ with the surplus $b$.
At $z$ a singleton would already violate the step
bound from $x$, since $b$ is off the exchange.
So would a $PQ$ reading, even allowing one moving
error saving a unit. A clean empty reading would
require a full step from offset zero to minus one.
Thus $z$ carries a surplus as well. A different
surplus has to be on the departing list. If inside
$I$, the common neighbor would have to carry this
different surplus too, impossible. This proves
the rule.

Write the middle choices as $(S,T)$ with $r$-sets
in $I,J$. We claim every $(S,T)$ with $i\notin S$
carries $b$. For the initial $T$ this holds by
connectedness inside $I-i$. Otherwise by connectedness
inside $J$ there is an exchange $T\to T-t+w$
where the assertion holds at $T$ and fails at
$T-t+w$. At the latter choice it must fail for
**every** $S$ avoiding $i$, by the same connectedness
inside $I-i$. Hence for each such $S$ the surplus
is on $t$. Reversing pools and using connectedness
inside $J-t$, the surplus at that $S$ stays on
$t$ for all $J$ choices omitting $t$. At the same
$S$, the surplus $b$ now persists throughout
all $J$ choices containing $t$. Indeed the first
exchange losing it while keeping $t$ would give
a surplus on another $J$ point. This would persist
at all choices omitting that point, including
one omitting both it and $t$.

We have obtained an empty reading with surplus
at **all** choices omitting $i$. At every choice
containing $i$ such a reading is impossible. Its
internal opposite has one, and two surpluses
would be on different names of opposite natural
membership, giving negative excess at distance
$q=n-r$. But take a choice omitting $i,t$,
whose surplus is on $t$, and exchange inside
$I$ to insert $i$. By the rule with pools reversed
this still has an empty reading with surplus.
This contradiction proves the claim, including
that the surplus is always the original $b$.

## The other half of the choices

At every choice $z$ containing $i$, the opposite
$-z$ carries $b$. A clean empty reading at $z$
would have negative excess to $-z$, and likewise
an empty reading with surplus. Also $z$ has a
forward neighbor, reached by removing $i$ and
adding a point of $J$, which reads $Q$ with
surplus $b$. Indeed the same neighbor is reached
from a middle choice omitting $i$ by removing
a different point of $I$. Thus $z$ cannot read
clean $L$ or $P$, since then $f=3$ there and the
forward step must give clean $LQ$ or $PQ$.

If $z$ reads $PQ$ with an omission, that omission
must be on $N_i$ and be different from $b$.
Indeed compare with every middle neighbor obtained
by removing $i$ and inserting another point of $I$.
The readings differ on two bits and both errors
must save a change to be within the step bound.
Thus the omitted name must move on every such
step, and cannot coincide with the surplus.

Consequently besides clean $PQ$ the possibilities
on this half are clean $R$, clean $Q$, and $PQ$
with an omission on $N_i$ different from $b$.
If clean $R$ occurs, it is the only state on
this half since no other state on this list can
neighbor it while $i$ stays present. Here and
below the half with $i$ present is connected
by exchanges within each pool.

### Excluding a high choice

Suppose $z$ is clean at $PQ$. Take a middle
neighbor $x=z-i+h$ omitting $i$. The exchange
from $x$ to $z$ is full, with changes
$$
                      N_h\sqcup(N_i-b)+P+Q .                  \tag{1}
$$
Let $g(w)=E(wK,-wK)$. Then $g(z)=1$ and
$g(x)\le1$ by the preceding list, since $-x$
cannot read $R$. On any exterior step $K\to T$
at $w=x,z$, the changes must avoid the names
distinguishing $wK,-wK$ by the
[remaining-distance test](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
At $z$ this protects every name of (1).

If $-x$ reads clean $PQ$ too, the same holds
at $x$. This contradicts [simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).
In the two remaining cases $g(x)=0$. We show
that at **some** exterior step at $x$ all names
in (1) are protected too.

* For $-x$ clean $Q$, only $P$ in (1) need be
  checked. The exterior interval at $x$ has
  full lists, common gains of size $s$, and a
  repeated gain extra at $x$. Each cell must
  hit $b,R,Q$, by comparison from $x$ with
  $Y$ where $f=3$, since $r+1<q$. The step
  cannot touch $Q$. Avoiding the row of $b$
  and the possible common column of $R$ forces
  $R$ as the repeated gain. Choose a column
  avoiding $P$ in the common gains.
* For $-x$ reading $PQ$ with an omission
  $c\in N_i-b$, only $c$ in (1) need be checked.
  Both $P,Q$ are protected. The same comparison
  with $Y$ again forces $R$ as repeated gain,
  so choose a column avoiding $c$.

In either case, at this step the whole full
exchange (1) persists. Thus all exterior changes
at $z$ must agree with the ones at $x$, since
$xT,zT$ are adjacent. But $x$ gains $s+1$
names and $z$ can gain only $s$, impossible.

### A new list on one point

The state on the half containing $i$ is therefore
constant. Indeed distinct remaining states cannot
be adjacent with $i$ present, since any omission
is off the moving lists. If the fixed reading is
a clean singleton $a$, replace $N_i$ by
$(N_i-b)+a$. If it is $PQ$ with omission $c$,
replace $N_i$ by $(N_i-\{b,c\})\cup\{P,Q\}$.
Now the new lists give point membership on the
whole middle product, and every other name is
constant. This product is connected and closed
under the internal antipode. The
[connected propagation obstruction](Opposite-Slices.md#propagation-along-a-connected-set-of-choices)
rules it out.

This excludes all empty readings with surplus.
A clean empty reading would require a surplus
on the departing list at a middle neighbor by
loss capacity, and hence is impossible. Finally
clean $L$ or $R$ cannot be adjacent to any other
remaining state by the step bound, even allowing
one moving omission. A constant clean state on
the whole middle product violates the same
connected propagation obstruction. This completes
the proof.

# Removing empty readings and their two leaves on three ranks

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Two ranks](Next-Ranks-Surplus.md) ·
[The thresholds](Opposite-Slices.md#two-distances)

## Result

Take a minimizing extension at $q+r=n$ with $q=2r+2$.
Thus $r\ge5$ by the [price through fourteen](Fourteen-Signs.md#the-theorem)
and earlier prices. Use a full shortest four-unit
interval with offsets one and the
[notation of the two ranks](Next-Ranks-Surplus.md#result).
We work on the three ranks $p=|x\cap J|$ equal to
$r,r+1,r+2$, called lower, middle and upper.
Read $x$ at exterior choice $K$. The lower
and upper ranks will also be called outer.

The following states exhaust the possibilities.

* On all ranks allow clean $P,Q,PQ,PR,LQ$, and
  $PQ$ with a static omission or an omission on
  a present point list. On the lower rank omit
  $LQ$ and also allow clean $R$. On the upper
  rank omit $PR$ and also allow clean $L$.
* On the middle rank also allow $PQ$ with a surplus,
  and $LPQ,RPQ$ clean or with an omission on a
  present point list. For $LPQ$ the omission
  must be on $I$, for $RPQ$ on $J$.

In particular there are no empty readings,
or readings $L,R$ with a surplus.

## The available states

Use [the preliminary list](Next-Ranks-Surplus.md#preliminary-list)
on the two outer ranks. The calculation there
uses just the distance $r$ from one endpoint,
the bound three below $q$, and the comparison
back at distance $r-1$. Thus it still gives on
the lower rank
$$
   P,Q,L,R,PQ,PR,\quad PQ\text{ with one omission},
   \quad\varnothing\text{ clean or with one list surplus}.
$$
The upper rank uses the reversed list.

On the middle rank use the
[one-error and leaf rules](Static-Exterior.md#result)
and [nonordinary clean states](Three-Step-Faces.md#the-other-clean-vertices).
These use the first-step comparisons within the
band and the loss and gain capacities, available
here. Besides the states of the result we may
have clean $L,R,LR$, a surplus at $L,R$ on
a missing point of $J,I$ respectively, and
the empty reading clean or with one surplus
including a static surplus. As before put
$g(x)=E(xK,-xK)\ge0$. By
[low exterior zeros](Low-Exterior-Zero.md#result)
$g(x)=0$ requires both offsets zero.

Call an empty reading with a list surplus an
$A$ choice, marking its missing point. On
one outer rank any step from $A$ retaining
the absence of the mark must stay in $A$.
A changed surplus must mark the newly departed
point. Indeed the two stationary errors would
cost two units, and a change of reading together
with correcting the surplus would also exceed
the step bound, even allowing a new omission
at $PQ$. A clean empty target would fail its
loss capacity on the reverse step.

Consequently on either outer rank the choices
outside $A$ are exactly those containing **all**
the marks used on that rank. To check this,
start at any non-$A$ choice and take a shortest
path within the rank to a marked choice.
On the last entry into $A$ the mark must be
the departed point. Any subsequent change of
mark again marks a departure. Thus the final
mark was present at the start, since no point
is used twice on the path. The converse holds
because a marked choice misses its own mark.

We need two more observations when going
between ranks.

1. From an outer $A$ choice to the middle, keeping
   the mark missing, the same rule applies with
   just one extra possibility. The reading may
   acquire $L$ or $R$ with a surplus. Again
   a changed surplus must mark the departure.
   This follows from the one-error
   list and the step bound, as above.
2. If one outer rank has no $A$, then there
   are no empty readings on that rank or the
   middle rank. Indeed a clean empty choice
   would force a surplus on the departing list
   at its neighbor on this outer rank by the
   loss bound. For a middle empty reading with
   surplus, choose a step to this rank avoiding
   its mark if any, and apply the step bound
   as for $A$. This works also for a static
   surplus.

## An entire middle half on a leaf

Here is a useful impossibility. Suppose for
some point $h$ every middle choice missing $h$
reads $a$ with the same surplus $\eta\in N_h$,
where $a$ is $L$ or $R$. Suppose there is no
middle empty reading with a static surplus.

Take $x$ on the half containing $h$. Compare
both with its opposite and with a neighbor
removing $h$ in the same pool. On a possible
error on $N_h$ the saving in changes is
the same in both comparisons, while an
error on another moving list can be avoided
by choosing the arrival. Thus the only
possibilities are a clean singleton different
from $a$, or $PQ$ with an omission in
$N_h-\eta$. In detail, a clean pair containing
$a$ gives zero excess to the opposite at a
wrong offset, while any other pair already
exceeds the step bound, except for such an
omission at $PQ$. A triple differs on at
least two reading bits, and an omitted triple
with two differences and two saved changes
would again give zero at a wrong offset.
With only one saved change a clean triple
containing $a$ would meet the distance bound
but has offset two, impossible next to the
offset-one leaf on a full step. Empty readings
and the other surplus leaves give negative
excess or zero at a wrong offset.

All the remaining states have offset zero
and agree throughout this connected half,
since all errors are off moves keeping $h$.
The step removing $h$ reverses the states on
the two sides, with excess one, contrary to
the [exchange test](Exterior-Freezing.md#the-exchange-test-when-the-thresholds-add-to-the-dimension).

## Marks on only one outer rank

Suppose some $A$ occurs below and none above.
Take any such lower $x$, missing the marked
$h$. On any step to the middle keeping $h$
absent, the result is a leaf $a$ with a
surplus, by the two observations. From
that leaf a step to the upper rank keeping
its mark absent can reach only clean $a$. Indeed
the surplus must be corrected, and the upper
list permits no simultaneous reading change
even with a new error, since $a$ differs from
$PQ$ in three bits.

If $h\in I$ or the surplus changes on the
way to the middle, the leaf's mark lies in
$I$ since the departure is in $I$. This
gives $a=R$. Then the entire
upper rank is clean $R$, by isolation and
connectedness. This is impossible. In fact,
whenever the upper rank is constant clean
$R$, the possible middle states are clean
$R,PR,LR$ or a surplus at $R$, by comparing
with an upper neighbor avoiding any mark.
A surplus cannot face any of these choices
at its opposite by negative excess or zero
at offset one. Thus the middle rank is entirely
ordinary, contradicting
[ordinary winding](Singleton-Winding.md#result)
on an antipodal cube obtained by pairing within
each pool. The reversed statement excludes
a constant clean lower $L$ as well.

We are left with $h\in J$ and $a=L$ with
the unchanged surplus for every lower mark. Not all lower choices can be in $A$.
Otherwise choose one uniformly and take a uniform
step to the middle rank. The result is uniform,
and with probability at least $(r+1)/(r+2)>1/2$
it is a leaf with surplus at $L$. Two such leaves
cannot be opposite.

Let $S$ be the nonempty set of lower marks. Then
$S\subseteq J$, $|S|\le r$ by the existence of
a non-$A$ lower choice. Every middle choice
missing some point of $S$ must be a leaf with
surplus at $L$. Indeed go back to the lower
rank by removing a $J$ point outside $S$.
The resulting choice is in $A$ and its mark
stays absent on the step forward. If $|S|\ge2$
some opposite choices each miss a point of $S$,
impossible. So $S=\{h\}$, and the entire half
missing $h$ has that one leaf with a fixed
surplus name, by connectedness with $h$ fixed.
This was just excluded.

## Marks on both outer ranks

If marks occur on both ranks they are the
same single point $h$. Indeed given different
marks one could take a lower choice missing
the first and containing the second, so it
and its opposite would both be in $A$, giving
negative excess. Say $h\in I$. The two outer
ranks missing $h$ now read empty with surplus
on $h$. The name is fixed on each rank.

Every middle choice missing $h$ is between
two such choices by two successive steps
keeping $h$ absent. It therefore has the
same surplus on $h$, reading either empty
or $R$. Indeed a changed surplus would mark
the first departure, which stays absent in
the second step, preventing the change back
to $h$. Thus the same name $\eta$ works on
all three ranks.

On the half containing $h$ in the outer ranks,
opposition to the empty surplus and adjacency
on removing $h$ leave only clean singletons,
clean pairs and $PQ$ with omission in $N_h-\eta$,
as in [the two ranks](Next-Ranks-Surplus.md#the-exchange-across-halves).
Every middle choice containing $h$ also
neighbors an empty surplus by removing $h$
to the upper rank. If it is opposite an empty
surplus, the same alternatives hold with one
possible addition, $LPQ$ with omission in
$N_h-\eta$. Indeed in testing the step one
can avoid any error on the arrival. A triple
must then have an omission in $N_h-\eta$
to save two changes and $h\in I$ determines
the leaf. A surplus at $PQ$ cannot mark $h$
and a surplus leaf would have negative excess. A static
empty surplus is impossible anywhere on
this middle half by adjacency to an outer
choice containing $h$, avoiding its error
point, since none of those choices reads
empty. A clean empty reading opposite a
surplus is impossible as well.

By [the leaf-half exclusion](#an-entire-middle-half-on-a-leaf)
there is some middle choice missing $h$
that reads empty. Fix its opposite $z$.
If $z$ reads $LPQ$ with omission $\zeta\in N_h-\eta$,
each outer neighbor retaining $h$ has to read
$PQ$ with that very omission, by the step
bound. For now use $C$ equal to the outer
choices containing $h$ in this case, and add
$z$ in all other cases. The proof of
[one absent gain](Next-Ranks-Surplus.md#one-absent-gain-throughout-the-half)
applies on each connected component of $C$.
It uses only the displayed possibilities
with their empty-surplus opposites, moves
keeping $h$, and distances below $q$ on an
exterior step. When $z$ is included it joins
the two ranks. When excluded, $z$ neighbors
a $PQ$ with omission $\zeta$ on each outer
rank. At both such neighbors the assigned
name is $R$, since $Q$ is present. Thus
in every case a single name in $RQ$ is
absent and never gained at all $xK$ for
$x\in C$.

For any low $x\in C$ choose $y=-x-i+h$
in $C$, using an exchange within $I$ for
an outer $x$, or to the lower rank for $x=z$.
The [exchange across halves](Next-Ranks-Surplus.md#the-exchange-across-halves)
now gives the same contradiction. If all are
high, $z$ is included so all read the same pair by connectedness
and the same exchange test excludes it. Thus
there are no marks on either outer rank.

## Remaining singletons and pairs

There are now no empty readings. There is
no clean lower $L$ or upper $R$, since it
would be constant on that entire outer rank,
already excluded. For a middle $L$ or $L$
with a surplus, take a lower neighbor keeping
the possible mark fixed. It would have to be
clean $L$ as well. Similarly use the upper
rank for $R$.

Finally a middle $LR$ would be constant
on the middle rank by adjacency. Indeed
no remaining singleton belongs to it, no
other clean pair can neighbor it, and even
an omitted triple differs in three reading
bits. This contradicts low exterior zeros
and completes the reduction.

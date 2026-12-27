# The first four-unit threshold exceeds three times the first three-unit threshold

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Below three times](One-Outer-Mark.md) ·
[Two outer marks](Two-Outer-Marks.md)

## Result

For a minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances),
$$
                      q+r=n\quad\Longrightarrow\quad q\ge3r+1 .
$$

By [the strict range below three times](One-Outer-Mark.md#result)
it remains to treat $t=q-2r=r$.
Use the same notation and a full shortest
four-unit interval oriented with offsets one.
By [two outer marks](Two-Outer-Marks.md#result)
at least one outer rank has no mobile empty.
Take this to be the upper. It has no empty
of any sort by the outer list and the loss
bound at a clean empty.

## If neither outer rank is marked

Suppose neither outer rank has a mobile empty.
The argument of [outer empties](Outer-Empties.md#no-mobile-empty-on-either-boundary)
applies with one modification to the path
of coordinates. We give the details at the
two ends of the band.

There is an interior mobile empty by
[empty rows](Empty-Rows.md#result), say
with a surplus on $I$. The whole upper
rank reads clean $R$ by its cone, since
the distance from the interior to that rank
is strictly less than $r$. The comparisons
to the upper rank at every interior choice
therefore still apply. They exclude leaves
at $L$, and a mobile empty on $J$ would
exclude the other leaves by reversal.
Without leaves the cube exit test for
mobile empties gives a mobile empty on
an outer rank, impossible. Thus all mobile
empties are on $I$. A clean empty cannot
depart in $J$, and a static one would
persist down to the lower rank, so neither
occurs. As before the interior states
are mobile empties, leaves at $R$ and
ordinary $P,Q,L,R,LR,PR$. In fact the
only other candidate from the interior
comparison, clean $RPQ$, would require
omissions at same-rank neighbors.

On the lower rank the [preliminary list](Next-Ranks-Surplus.md#preliminary-list)
without empties allows the additional
clean pair $PQ$ and $PQ$ with an omission.
An omission cannot occur. Move one rank
up avoiding the possible mark at the
start and keeping its omission point
fixed if it has one. Every such step
must correct that omission since there
are no omissions in the interior. It
cannot reach a clean state different
from $PQ$, since that would spend two
extra changes. To a mobile empty or leaf
even a new list saving would not suffice,
as there are at least two reading changes
in addition to correcting the omission.
Clean $PQ$ is unavailable there.

For an interior mobile empty on $i\in I$
the descending cone of
[outer empties](Outer-Empties.md#no-mobile-empty-on-either-boundary)
again reaches a lower clean $R$ keeping
$i$ absent. Indeed avoid both the initial
and current marks on the way down.
All clean pairs at the final step are
excluded by comparison with the original
empty at distance less than $r$.
The [two-error comparison](Outer-Empties.md#two-errors-leave-no-space-for-one-further-gain)
thus excludes a mobile empty opposite
clean $R$.

Use now the ordered path
$$
                    Q,\ PQ,\ P,\ PR,\ R,\ LR,\ L .
$$
No $LQ$ occurs, so these are consecutive
on the ordinary cycle with no edge between
the ends. As in the [five-coordinate cut](Outer-Empties.md#a-cut-on-the-five-remaining-coordinates),
give the mobile empties and leaves coordinate
$R$ and put first at a singleton tie the
side gaining the preceding neighbor's
additional name on the cycle. In particular
at $Q$ this is $L$. The ordinary orientation
and exchange tests still forbid an ordinary
switch. On a move keeping a surplus mark
fixed, its side remains at coordinate $R$.
The only way it can change to clean $R$
is from a leaf, whose opposite cannot
be $R,PR,LR$. The opposite coordinate
therefore cannot reach or cross $R$.
Thus switches still require moving the
mark and there are none within an outer
rank, contradicting [star transport](Star-Cuts.md#transport-on-a-band).

## A lower mark on I

The [lower $I$ argument](One-Outer-Mark.md#a-lower-mark-on-i)
only needs an upper clean $R$ to start it.
For a mobile empty on $I$ in the lower
rank, the increasing cone proof gives the
three states there up to distance $r-1$.
At the last step the alternatives to a
clean $R$ from the cone proof would be
a mobile empty, a leaf, a pair containing
$R$, or $RPQ$ with omission. All are
absent on the upper rank. Thus the
argument applies and eliminates lower
marks in $I$.

## All lower marks on J

We have some marked $r$-sets $S$ in $J$
with marks $f(S)\notin S$, as in
[the fixed-subset cone](One-Outer-Mark.md#a-cone-for-a-fixed-subset-of-j).
The [reciprocal pair exclusion](One-Outer-Mark.md#two-disjoint-marked-subsets)
uses only the interior and thus holds
at $t=r$. If not all $r$-sets are marked,
this again leaves a single mark.

Suppose all $r$-sets are marked. For a
uniform disjoint pair $S,T$ we have
$\Pr(f(S)\in T)=1/2$, since $q=3r$.
Thus in **every** disjoint pair exactly
one of $f(S)\in T$ and $f(T)\in S$ holds.
Fix $S$. All $r$-sets $T$ outside
$S\cup\{f(S)\}$ have $f(T)\in S$.
This latter mark is constant as $T$ varies.
Indeed these $T$ form a connected Johnson
graph, and on each step their marks are
off the moving points, hence unchanged
by the [row rule](Empty-Rows.md#the-row-rule).
Write $k(S)\in S$ for the constant.
For adjacent $S,S'$ choose the same $T$
outside $S\cup S'\cup\{f(S),f(S')\}$.
This is possible since $2r-3\ge r$.
It gives $k(S)=k(S')$, forcing one
point in all $r$-sets, impossible.

## One last step to the upper rank

There is now a single mark $i\in J$.
The whole lower half missing $i$ is
the same empty with surplus $\eta\in N_i$.
By the fixed-subset cone, all interior
choices missing $i$ are this empty,
$L+\eta$ or clean $L$.

Take an upper $z$ missing $i$. We claim
that $z$ reads $L$ or $LQ$. Take a
predecessor still missing $i$, choosing
the step to avoid a possible mark at $z$.
The predecessor must read clean $L$,
since an off-step surplus at an empty
or leaf can only be corrected without
a reading change to reach an ordinary
state, and an extra error at $PQ$ would
be impossible. More precisely a leaf
predecessor can also correct to clean
$L$ itself. Thus the upper list and
adjacency give the claim.

When $z$ reads $LQ$, for **every**
$j\in z\cap J$ choose a lower $x$ missing
$i$ and with $x\cap J\subseteq z\cap J-j$
and $x\cap I\supseteq z\cap I$.
Then the distance $xK,zK$ is $r$ and
their excess is three, from the stationary
surplus and two reading differences.
Every step $z-j+h$ toward $x$ is full.
It reads clean $L$ by the cone at the
preceding rank. Indeed the reverse step
from offset one ends at zero, and an
empty with stationary surplus would
differ on three extra names. Hence the
losses are exactly $N_j+Q$. By the
[common lower palette](Signed-Intervals.md#separation-by-the-departing-and-arriving-points)
the step $z-j+i$ also retains $L$.

Every upper choice containing $i$ can
be reached by just such an insertion
from an upper $z$ missing $i$. If $z$
reads clean $L$ the same conclusion follows
by ordinary adjacency and the upper list,
since an omitted $PQ$ has three reading
differences from $L$. Consequently all
upper choices containing $i$ read $L$
or $LQ$. The [single-mark propagation](One-Outer-Mark.md#the-single-remaining-mark)
now forces mobile empties on the upper
rank and finishes the proof.

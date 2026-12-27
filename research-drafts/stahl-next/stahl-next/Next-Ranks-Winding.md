# The first four-unit distance is at least two beyond twice the first three-unit distance

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Even boundary](Even-Central-Rank.md) ·
[States on the next ranks](Next-Ranks-Surplus.md)

## Result

In a minimizing extension in the
[actual marked setting](Opposite-Slices.md#two-distances),
$$
                  q+r=n\quad\Longrightarrow\quad q\ge2r+2 .
$$
In particular $n\ge3r+2$ in this case.

By the [even boundary](Even-Central-Rank.md#result)
it suffices to exclude $q=2r+1$. Use the graph
and notation of [the state reduction](Next-Ranks-Surplus.md#result).
We give the changes to the
[orientation argument](Central-Orientation.md#result)
required by the two additional clean pairs $PR,LQ$.

## Keeping just the losses fixed

Call a step full when its Hamming distance is
$2s+1$. Suppose the step $A\to B$ is full,
from high (offset one) to low (offset zero).
Make simultaneous exchanges away from the
points of this step on paths from $A$ to $A'$
and $B$ to $B'$, of the same length and distance
$t\le r$. Suppose both paths have excess at
least two between their endpoints.

**The $s+1$ names lost on $A\to B$ cannot all
keep their respective starting values at both
endpoints $A',B'$.** This is a one-sided version
of [simultaneous freezing](Exterior-Freezing.md#a-simultaneous-extension-obstruction).

Indeed a path with excess at least two and
remaining distance $t\le r$ uses only names
distinguishing its endpoints in the first step,
since the remaining distance $t-1$ allows at
most two. Thus under the contrary hypothesis
after both first steps all $s+1$ losses persist.

Here is the local capacity observation. Whenever
all $s+1$ losses persist, the new vertex on
the first path has offset at least one by
loss capacity, and the one on the second
path has offset at most zero by gain capacity
on reversing the step between paths. So neither
first step along a path was full, since a full
step interchanges offsets zero and one. Each
path has step excess at most zero, retaining
excess at least two for the remaining segment.
In fact the offsets are unchanged. From high,
gaining at most $s$ and retaining offset at
least one forces at most $s$ losses, and with
step excess at least zero by the remaining
bound, both counts equal $s$. From low use
the reversed argument. Thus across the paths
the new step again has the same $s+1$ losses
and exactly $s$ gains.

For iteration it suffices to assume **at least**
$s+1$ losses between the paths, high and low
offsets, and the indicated fixed names. The
same proof repeats, ultimately impossible at
distance zero. This proves the assertion.

We use it on exterior paths from $K$ to $V$.
Put $g(x)=E(xK,-xK)$. At $g\le1$ such paths
have excess $3-g\ge2$. As before call the
names distinguishing $xK,-xK$ protected there.
When $g\le1$ they remain fixed on the first
exterior step and at the far endpoint. Thus
for a high to low full step with $g\le1$ on
both choices, its $s+1$ losses cannot all
be protected at both choices.

## Labels

Use the following labels on the graph.

| State | Label |
|---|---|
| $P$ or $PR$ | $Q$ |
| $Q$ or $LQ$ | $P$ |
| $PQ$ with static omission $c$ | $c$ |
| clean $PQ$ or $PQ$ with moving omission | none |

The names of labels are chosen to agree with
[central orientation](Central-Orientation.md#result)
when $PR,LQ$ do not occur. Call clean $PQ$
the reference and a moving omission simply
a mark. Distinct labels cannot be adjacent.
Every opposite pair carries a label, since
two marks or a mark and the reference give
$g<0$, and two references are excluded by
[low exterior zeros](Low-Exterior-Zero.md#result).

Consider the subgraph in which the only
label on the two sides is $c$. We must again
choose a side carrying $c$, equivariantly
under opposition and without changing sides
on an edge. The static case is unchanged.
For the rest take $c=Q$ by symmetry. If there
is a $PR$ on either side, choose that side.
Otherwise choose the side reading $P$, breaking
ties by the exterior gain extra $R$ as before.
In this subgraph $LQ$ cannot occur, nor can
$PR$ occur on both sides of a vertex.

## The exceptional order of two gains

When the first side $x$ has a mark $\eta\in N_i$
and $-x$ reads $P$, we have $g(x)=0$ and
protected set $(U-\eta)+Q$. The
[table of repeated extras](Central-Orientation.md#opposite-choices)
applies without change. The endpoint distances
after an exterior step are still below $q$,
since $r+2<q$. The same holds for the exclusion
of a mark opposite a static deletion.

We again rule out the order $(R,\eta)$ on
$x,-x$. Let $A$ be this family, and take
$y=x-h+l$ retaining $i$. We show $y\in A$.
The step bound still permits only the reference
or a mark at $y$, and a changed mark has to
be on $N_l$. Thus $-y$ has label $Q$ by
adjacency to $-x$. If it reads $P$ the
[same proof](Central-Orientation.md#the-last-order-in-the-table-is-impossible)
applies. We only need to exclude $-y$ reading
$PR$.

If $y$ has a mark, it is on $N_i$ or $N_l$.
Hence $g(y)=1$ and the losses $N_h+R$ from
$-yK$ to $-xK$ are protected at $-yK$.
They also persist on an exterior step at
$-xK$ since there $N_h$ is protected and
the extra $R$ is exclusive to $xK$. But
$-xK$ takes a full exterior step, contradicting
the local capacity observation.

If $y$ is the reference, $g(y)=2$. The losses
on $yK\to xK$ and $-yK\to -xK$ are respectively
$$
                           N_l+\eta,\qquad N_h+R .
$$
They persist on the steps at $xK,-xK$ by
protection and the stated order of the extras.
Thus **every** exterior step at $yK$ and $-yK$
must change a name from its respective displayed
set, since the exterior steps at $xK,-xK$ are
full. Both sets belong to $U+Q+R$, the names
distinguishing $yK,-yK$, and they are disjoint.
This contradicts the
[two-step comparison](Pair-Row-Shortages.md#the-two-comparisons-at-a-neighbor).
Indeed for $g=2$ a step touching the distinguishing
set is full and touches exactly one member, and
steps on opposite sides off one another's row
and column cannot touch different members.

We have proved the propagation condition. By
[the cube test](Next-Ranks-Surplus.md#a-propagation-test-for-marked-choices),
with a departure instead of an arrival, the
presence of this order would give one fixed
omission $\eta$ throughout the half containing
$i$ and clean $P$ throughout the other half.
Replacing $N_i$ by $(N_i-\eta)+Q$ contradicts
[connected propagation](Opposite-Slices.md#propagation-along-a-connected-set-of-choices).

## Edges meeting the added pair

On edges without $PR$ the
[side-choice proof](Central-Orientation.md#choosing-a-side)
now applies verbatim. For an edge with $PR$,
write $x$ for the first side reading $PR$,
$y=x-h+l$. Suppose the second side is chosen
at $y$.

Then $y$ reads $P$ or has a mark $\eta$ on
$N_l$ by adjacency to $PR$. The second side
$-y$ reads $P$ or $PR$. In particular, for
$y$ reading $P$ opposite $P$ the extra at
$yK$ is $Q$, and if $y$ has a mark opposite
$P$ the extra at $yK$ is $\eta$ or $L$.
The step $xK\to yK$ is full with losses
$$
                               N_h+R .
$$

If $-x$ reads $P$ or has a mark then $g(x)=1$.
In the latter case its mark is on $N_l$ since
the step to $-y$ removes $l$. Thus the losses
are protected at $xK$. When $-y$ reads $PR$
they are also protected at $yK$, where $g(y)=1$.
This contradicts one-sided freezing. When
$-y$ reads $P$, they persist at $yK$ by the
order of its exterior gains. But the step
there is full, contradicting local capacity.

There remains the case $-x$ is the reference.
Then $-y$ can only read $P$. For $y$ reading
$P$ this is already excluded by the
[ordinary orientation lemma](Singleton-Winding.md#the-orientation-lemma)
at the tie $y,-y$. For $y$ marked we have
$g(x)=2$ and the losses on $xK\to yK$ and
$-xK\to -yK$ are respectively
$$
                               N_h+R,\qquad N_l+Q .
$$
They persist at $yK,-yK$ on the two full
exterior steps. For the second set this uses
the extra $R$ at $-yK$, with $\eta$ either
exclusive to $yK$ or avoidable in a common
gain column. More explicitly, we can use
**every** cell at $yK$ and every cell outside
one possible column at $-yK$. By local capacity
the steps at $xK,-xK$ in these cells must
touch the respective displayed sets. Again
the two-step comparison at $g=2$ rules out
these disjoint touches. This proves the
side-choice rule.

## Winding

Use any antipodal cube paired within pools
with one mixed pair. Take the
[odd plane map](Even-Central-Rank.md#winding-on-the-middle-product)
from the labels and the side-choice rule.
All edges still avoid zero. If each side
of a square uses at most one distinct label,
the map there lies in an open half-plane.

If two distinct labels occur on one side,
neither can be represented by $PR$ or $LQ$
on this square. Indeed those pairs have
at least three differences off the natural
lists from any state with a different label,
impossible within two exchanges. Thus we
have two actual stable deletions at distance
two. The two intermediates are high by
saturation, and they must be the reference,
since neither added pair can neighbor both
labels. The square either retraces its
segments or would have two distinct stable
deletions on the other side as well. The
[unused cell argument](Even-Central-Rank.md#a-square-with-alternating-deletions)
excludes the latter, as it used no rank
condition at that cell.

Thus every square has zero winding, hence
every cube loop does by commuting exchanges
and canceling backtracks. A path to the
opposite followed by its antipodal image
has odd winding as before, a contradiction.

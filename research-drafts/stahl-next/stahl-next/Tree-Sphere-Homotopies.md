# The individual degree of every sphere of short visits

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Relative degree](Tree-Opening-Spheres.md#the-relative-count) ·
[The calibrated polygons](Tree-Opening-Polygons.md#the-equal-face-interpretation-when-two-points-are-omitted) ·
[The polygon obstruction](Tree-Polygon-Contractions.md#the-individual-obstruction)

## All the spheres give the same class

Let $m=2s+1\ge3$, $a=2s$. Fix centers $p,q$. Use the
[equal faces and spheres](Tree-Opening-Spheres.md#the-relative-count)
with time origin retained. Identify schedules with the same
positive visits and times, dropping zero intervals. Allow
time translations with the complementary continuation.

**Any two sphere maps into the equal faces are homotopic,
up to an orientation-preserving change of coordinates.**
In particular for every system of tests as in the relative
count, nonvanishing on the equal faces, one has
$$
                            D_U(G)=1                             \tag{1}
$$
for **each** order $U$. Indeed the degrees agree by the
homotopy below, and their sum is $(4s)!$ by the relative
count. This prevents localization to selected orders even
with nonlinear tests on the equal faces.

It suffices to connect adjacent transpositions in a cyclic
order of the ordinary points. Only one additional visit at
a time is needed. The intermediate paths can be chosen to
be spanning tree paths after inserting zero-time visits.

## The slots that change

Write the ordinary order as
$$
                   W=(x_1,\ldots,x_a,y_1,\ldots,y_a).
$$
On the sphere $\sum|z_j|=1$ slot $j$ has duration $|z_j|$.
For positive sign choose both centers and neither $x_j,y_j$.
For negative sign choose neither center and both $x_j,y_j$.
For every $i<j$ take $y_i$, and for every $i>j$ take $x_i$.
These are precisely the visits $A_j,B_j$ of the relative
count.

Rotating $W$ by one step to the left, use the coordinates
$$
                          (z_2,\ldots,z_a,-z_1).
$$
This linear map has determinant one because $a$ is even.
The new schedule starts at the former time $|z_1|$ with
the complementary continuation. Translating by the
corresponding fraction of $|z_1|$ gives the homotopy.
Consequently it suffices to swap two adjacent entries
$x=x_i$ and $x'=x_{i+1}$ in the first half.

Only the readings of $x,x'$ change. Before slot $i$ both
are present, and after slot $i+1$ both are absent. In the
two relevant slots the old readings are
$$
\begin{array}{c|cc}
               & + & - \\
    i          & \{x'\} & \{x,x'\} \\
    i+1        & \varnothing & \{x'\}.
\end{array}
$$
The swap replaces each singleton $\{x'\}$ by $\{x\}$.

During the first half of the homotopy replace the reading
in slot $i$, and during the second half replace it in slot
$i+1$. In a slot being replaced use the **new visit first**,
for the increasing fraction of the original duration, then
the old visit for the rest. If the visits coincide keep the
slot unchanged. Throughout, the singleton readings consist
of some copies of $\{x\}$ followed by some copies of
$\{x'\}$. The construction is continuous also at $z_j=0$,
as the whole duration of that choice then vanishes.

## Realizing the homotopy on tree faces

Work on any orthant, retaining visits of duration zero as
needed. Count transitions with the complementary closing
gap. Each center has the same odd number $t$ of changes
as before, with $t\le a-1$ since there are $a$ original
slots. Every ordinary point other than $x,x'$ changes
exactly once.

The points $x,x'$ also change once each unless there are
both kinds of singleton. In that case their readings pass
in order from both present through $\{x\}$ and $\{x'\}$
to neither present. Hence $x$ changes once and $x'$ three
times. Here the states with both and neither can be read
across the complementary cut when necessary. If *all*
slots have singleton readings, which can occur only at
$a=2$, the change from $\{x\}$ to $\{x'\}$ already leads
to the complement, so both points change just once.

In every gap pair the departing points with the arriving
ones to make exchanges. At a transition from $\{x\}$ to
$\{x'\}$ always exchange these two points with one another.
If the centers also change in that gap, they move in the
same direction, and the remaining ordinary points supply
the two opposite moves. More generally each change of
the centers uses two distinct ordinary points. When $x'$
has degree three, at most two of its edges can be to centers,
because one is to $x$. Assign different centers on those
two occasions if both occur. This is possible independently
at each gap by interchanging the center assignments.

The resulting graph is a forest. All vertices outside
$p,q,x'$ have degree one. The centers are never paired to
one another, and there is at most one edge from $x'$ to
each center. All degrees are odd. To connect any two
components replace an exchange in one by two exchanges
through a vertex of the other. The starting membership
of that vertex determines the allowed order uniquely.
Give the intermediate visit zero time. This joins the
components without changing the recorded visits or making
a cycle. Repeating gives a spanning tree on $2a+2$ points
with $2a+1$ exchanges.

This proves that every schedule used in the homotopy is
on an equal face. The formulas are continuous on finitely
many pieces and agree on overlaps after the zero intervals
are dropped. Compatible tests therefore give a homotopy
of their restrictions as well, proving (1).

# Dependence on the departure set in the middle of a five-unit interval

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First steps](First-Five-Units.md#a-zero-on-the-exterior) ·
[Partial predictions](Three-Repeated-Names.md#the-partial-prediction)

## Setting and result

Take any complementary monotone extension in the
[actual marked setting](Opposite-Slices.md#two-distances)
and write $r,q,t$ for the first three-, four- and
five-unit distances. Put $m=n-t$, $p=\lfloor t/2\rfloor$.
Suppose
$$
              t\ge100000,\qquad m+1<r,\qquad m\le2p/3,
                          \qquad t-p<q .                        \tag{1}
$$
Take a shortest five-unit interval with $X=IK$,
$Y=JK$, $Z=Y^c=IV$, oriented with high $X,Z$.
Suppose every common loss list for $X,Z$ on $I$ is full.

For every arrival set $T\subseteq J$ of size $a=p$ or $t-p$,
vary the retained set $S\subseteq I$ of size $t-a$.
The set of gains from $X$ at $STK$ satisfies one of two
conclusions.

* It is fixed with size $sa+1$ except on a fraction
  at most $20/t^2$ of choices of $S$.
* It takes two values of size $sa+1$, differing by one
  exchange, determined by membership of a single index
  $i\in I$. This holds on **every** choice of $S$.

In the first case we also describe any exceptions,
in particular the possible changes in the offset.
We will use the metric conclusion in the last section.

## The central readings

Use the [endpoint arrays](First-Five-Units.md#a-zero-on-the-exterior).
With the usual offsets $z(X)=z(Z)=1$ the palettes are
$$
       P(X)=U+A_I+L+R+P,\qquad P(Y)=U+N,\qquad |N|=st+2 .
$$
The $A_i$ are disjoint $s$-lists on $I$. The loss lists at
$X,Z$ for departure $i$ are $A_i+L,A_i+R$, since two
different extra losses on one side would give distance
$2s+2$ on an exchange. Write $G_j,F_j$ for the gain
lists at $X,Z$ for arrival $j\in J$, both of size $s$
inside $N$.

Write $x=ST$, suppressing the fixed $K$, and
$-x=(I-S)(J-T)$ for its opposite still at $K$.
Use $H_x$ for the reading on $L,R,P$ and $B_x$ for the
set of gains from $X$, a subset of $N$. An error in the
$I$-lists is a name on $A_i$ differing from membership
of $i$ in $S$. A surplus occurs at $i\notin S$, an
omission at $i\in S$. Call such an $i$ marked.

The [partial prediction](Three-Repeated-Names.md#the-partial-prediction)
uses only that the distances to the endpoints are at
least two and less than $q$. The two excesses to $X,Y$
are $e$ and $5-e$ with $e\in\{2,3\}$ and only names
distinguishing the ends change. There is at most one
error in all first predictions together. At $e=2$ the
predictions from $Y$ are exact and at $e=3$ those from
$X$ are exact. These predictions together require the
$I$-lists correct, $L$ absent, $R$ present, every $G_j$
for $j\in T$ present and every $F_j$ for $j\notin T$ absent.

On exchanging two points within $I$ avoiding the current
mark at least $s-1$ names are lost and at least $s-1$
gained. Thus $-1\le z(x)\le2$ by the
[capacities](Signed-Intervals.md#separation-by-the-departing-and-arriving-points).
The possibilities are
$$
 \begin{array}{c|c|c|c|c}
 e & H_x & A\text{ errors} & z(x) & |B_x|-sa\\\hline
 2 & LR,\ RP & 0 & 1 & 1\\
 2 & R & \text{surplus} & 1 & 1\\
 3 & R,\ P & 0 & 0 & 1\\
 3 & RP & \text{omission} & 0 & 1\\ \hline
 2 & R & 0 & -1 & 0\\
 3 & RP & 0 & 2 & 2
 \end{array}                                                     \tag{2}
$$
Indeed losses from $X$ above $sa$ number $w=3-|H_x|$
plus the number of omissions minus the number of
surpluses. Thus $z(x)=1+e-2w$. At $e=2$ the name $R$
is present and only a surplus is possible, requiring $L$
absent. At $e=3$ use the reversed rules.

Call the first four rows ordinary. Use $C_+$ for the
surplus row and $C_-$ for the omission row. A clean
vertex has no $A$ error. A marked vertex has **all** its
predictions in $N$ correct. In comparisons the $A$-lists
contribute the baseline $s|S\triangle S'|$ plus one per
differing error on a stationary point and minus one per
differing error on a moving point. An error identical on
both sides has no adjustment.

All the arguments below that reverse surpluses and
omissions use the transformation interchanging $X,Z$
and complementing the intermediate vertices. This
interchanges $L,R$ in the notation, interchanges
readings $R,RP$ after complementation, and complements
the $B$ sets within $N$.

## Changes at fixed arrivals

Fix $T$. At offset $-1$ every $I$ exchange must keep a
surplus on the departing point by the loss bound.
Thus every neighbor is $C_+$ marked on that point.
Dually at offset two every neighbor is $C_-$ marked on
the arriving point. Two vertices of the same unusual
offset have distance at least three. At distance two a
common neighbor would require two different marks.
Disjoint balls of radius one bound the combined fraction
of these unusual offsets by
$$
                              \frac{2}{1+p(t-p)}.                \tag{3}
$$
Ordinary vertices are connected. The unusual offsets
are independent, and in the link of each the neighbors
are ordinary and connected by changing one index at a
time. So one can bypass unusual offsets along any path.

If adjacent ordinary vertices have different $B$ sets,
their equal sizes require at least two changes there.
Thus either one end is marked on a moving point and
the other is clean with the same $H$, or both ends
are marked on moving points. In every case the two
sets differ by just one exchange.

A mark stationary on an edge forces the other end
ordinary with the same $B$. Indeed the unusual offsets
would require a moving mark. Either the error remains
or its correction costs one, offset by at most one
for a new moving error.

Two adjacent $C_+$ vertices have the same $B$.
If both marks move, say on the two points exchanged,
use a common neighbor omitting both points to keep each
mark stationary in the comparison with that neighbor.
Likewise for two $C_-$ vertices. In particular all
neighbors of an unusual offset have the same $B$.

If $B$ changes between a $C_+$ and a $C_-$, the two
marks are on the same point $i$, the arrival in the
step from $C_+$ to $C_-$. The two erroneous names are
different since we need both savings to cover the $B$
exchange and the change in $P$. This gives the second
conclusion of the theorem, with $C_+$ throughout the
half missing $i$ and $C_-$ throughout the half containing
$i$. Here are details of propagation.

Start with the changing edge adding $i$ and removing $h$.
Perform a parallel exchange on points outside $i,h$ at
both ends. Each end remains ordinary with its respective
$B$ since the mark was stationary. The new changing edge
must again have the same types and marks. Indeed a clean
end would have the same reading as the other new end,
whereas from the original marked end a step keeping $i$
can only reach a clean end with its original reading.
To change from $C_+$ to $C_-$ or conversely on such a
step requires a new moving mark, which could not be on
either $i$ or $h$. Hence neither a type change nor a
clean end is possible. The original erroneous names also
persist, since two stationary error changes cost two.

We also allow changing $h$ in the starting edge. Fix the
$C_+$ end and insert $i$ while removing $h'\ne h$.
The new neighbor is adjacent to the old $C_-$ end by
a step keeping $i$, so is ordinary with that same $B$.
It cannot be clean $R$, since the stationary omission
would be corrected and the reading changed. Thus it is
$C_-$ marked on $i$ as before. The reversed argument
fixes the other end. This reaches all edges changing
$i$, since the incidence graph between sets missing $i$
and those containing $i$ is connected. The erroneous
names are fixed on their respective halves.

## A clean end of a changing edge

It remains to treat changes between clean $R$ and $C_+$,
and the reversed changes between clean $RP$ and $C_-$.
Call a clean ordinary $R$ vertex $y$ a center if it has
such a change. Let $D\subseteq S_y$ be the set of
departures on which some such change occurs.

For $i\in D$, every neighbor $x=y-i+j$ is $C_+$ with
the **same** surplus name on $i$. Indeed on a changing
step the correction in the moving lists saves one, so
the step is full. Its loss list at $y$ omits that surplus
name from $A_i$. Every step removing $i$ therefore retains
it. These neighbors all have the same $B$ by the preceding
section.

In fact this value $B_1$ is common to all $i\in D$.
For two departures take two different arrivals. After
both exchanges the new vertex is reached from each
single-exchange neighbor with its mark stationary.
Thus the $B$ values agree.

Write $B_0=B_y$. Every exchange removing an index
$h\notin D$ gives another clean $R$ center with the same
$D,B_0,B_1$. In detail let $y'=y-h+j$. It is ordinary
with $B_0$ by the definition of $D$ and cleanliness
of $y$. For $i\in D$ compare $y'$ to $y-i+j$, which is
$C_+$ marked at $i$ with value $B_1$. The only possible
alternatives for $y'$ are clean $R$ or $C_-$ marked at
$i$. The latter would require both a stationary error and
a change of reading from $y$, impossible. Thus $y'$ is
a center with all indices of $D$ active. The return step
to $y$ does not change $B$, so the same argument backwards
shows equality of the active sets.

Consequently every retained set containing $D$ is a
center of this kind. If $D$ is a singleton $\{i\}$,
we obtain the second conclusion, with clean $R$ on
the half containing $i$ and $C_+$ on the other half.
In the reversed case the corresponding conclusion has
$C_-$ on the half containing $i$ and clean $RP$ on the
other half.

## Bounding the remaining centers

Assume now neither of the two types of dependence on one
index has occurred. Every center then has at least two
active departures, and its reversed counterpart at least
two active arrivals.

Change the value on each center from $B_0$ to $B_1$, and
do the same for the reversed centers. This makes $B$
constant on the ordinary vertices by connectivity.
Indeed edges from a center go only to centers in its
own class or to the marked neighbors just described,
and all other edges already had equal values.

Consider two clean $R$ centers. If their retained sets
have distance greater than $m+2$, remove a different
active point at each. Choose arrivals so that each
removed point belongs to the other new retained set.
This is possible by inserting it there if necessary.
The two new $C_+$ vertices have the same $B$ by the
constancy just proved and the same $H=R$. Both surplus
errors save a change. This gives excess $-2$ at distance
greater than $m$, impossible since complementation and
minimality of $t$ give excess at least $-1$ there.
Thus the centers have diameter at most $m+2$, and the
same holds for the reversed family separately.

For completeness a family $\mathcal A$ of $(t-a)$-subsets
of $I$ of this diameter occupies a fraction at most
$$
                  \exp\big(-(p-m-2)^2/(8t)\big).
$$
Assume it is nonempty. For a uniform set take the distance
to $\mathcal A$. Couple a second uniform set at distance
$p$ from the first. The sum of the two distances to
$\mathcal A$ is at least $p-m-2$, so the mean distance
is at least half that value. Expose the first $t-a$
entries of a random order of $I$ to obtain the first set.
At each exposure the conditional expectations for different
entries differ by at most one, by coupling continuations
via the transposition of the entries. The martingale
lower-tail inequality gives the stated bound for distance
zero. Adding the two bounds to (3) gives at most $20/t^2$
under (1).

## Ordinary representatives and distance

Call all ordinary vertices outside the remaining centers
regular. In the one-index cases all vertices are regular.
Write $B(T)$ for the common value on regular vertices in
the constant case. In the one-index cases use $B(T)$
with the membership of the determining index specified.
The preceding proof gives precisely three possible patterns
in these cases.
$$
 \begin{array}{c|c}
   i\notin S & i\in S\\\hline
      C_+ & C_-\\
      C_+ & \text{clean } R\\
      \text{clean } RP & C_-
 \end{array}                                                    \tag{4}
$$
In each marked half the mark is $i$ and the erroneous name
is fixed. On an exchange inside $I$ keeping a mark
stationary, the other end is regular with the same $B$.
Indeed an exceptional center can only neighbor a marked
vertex through a step moving the mark.

Two specified values $B(T),B(T')$ are called compatible
if they give no conflicting prescriptions on the same
determining index. Then
$$
             |B(T)\triangle B(T')|\le s|T\triangle T'| .        \tag{5}
$$
To see this, move from $T$ to $T'$ by exchanges in $J$,
with at most one insertion or deletion for the rank
difference. In the last case orient from smaller to larger
and insert last, removing an $I$ point at the same time.
Choose the retained set uniformly subject to the at most
two index prescriptions and remove a uniform unprescribed
point if needed. The set after the removal is again uniform
conditioned on the prescriptions.

For each vertex the probability of irregularity is at most
$8\cdot20/t^2$ since the conditioning event has probability
at least $1/8$. At the last removal the chance the moving
point is marked at one of its ends is at most $2/(p-2)$,
by conditioning on either retained set. A union bound
over at most $t+1$ vertices permits all regular choices
with no mark on that removal.

At each exchange inside $J$ the $B$ distance is at most
$2s$ by evenness. At the insertion at most $s+1$ is
available after the departing list, whereas $|B|$
increases by $s$. Its distance is therefore $s$.
Adding gives (5).

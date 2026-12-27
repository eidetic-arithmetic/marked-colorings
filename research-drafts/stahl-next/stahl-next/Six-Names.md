# Six names on a shorter cycle

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On sixteen points put four weight units at distinct points or
with just one double mark. Prescribe five four-sets covering
all points, with repetitions allowed. Suppose ten intersecting
families of five-sets, each contained in an intersecting family
with empty intersection, together supply demand
$$
            1+e(S)-\#\{R:R\subseteq S\}
$$
at every five-set $S$. Here $e(S)$ is the sum of the point
weights on $S$, and $R$ runs through the five prescriptions.
**This is impossible.**

This gives a second proof of the
[last case of Stahl at rank five](Stahl-Five.md#excluding-the-last-fifteen-profiles).
The unprescribed restrictions there admit
[nonstar completions](retained-five.md#a-restriction-bound-in-every-rank).
Here the rows only have to cover the points. The
[three-mark proof](Upper-25-Last-Profile.md#theorem) uses the
stronger incidence condition and does not need the completion
hypothesis.

We enlarge the ten families to maximal intersecting nonstars.
Their total size must be at least
$$
                 \binom{16}5+4\binom{15}4-5\cdot12=9768.
                                                               \tag{1}
$$

## What suffices on a cycle

Assign a family to a center. Its exceptions are its members
missing the center. A list of sets hides the exceptions if
every exception contains at least one set on the list. We
will place an edge inside each listed set on a cycle. Stable
sites on the cycle then cannot be exceptions.

It suffices to find **four** families whose lists together
with any four prescribed rows can be hit by the
[linear forest schedule](five.md#a-general-cycle-lemma).
We use only the sizes in this schedule. An item meeting
deleted points can be omitted, since no surviving site can
contain it. The same schedule works on a sublist by padding
or skipping the corresponding steps.

Indeed pay these four names at their centers, up to the
available weights there. If three or more payments are
possible, make just three. Pay the last unit with an incident
prescription. On a cycle hitting the other four rows and the
exceptions of the three paid names, the remaining seven
names would cover every stable site. Schrijver requires eight.

Otherwise let $h\le2$ be the number of payments made, paying
as many as possible. Delete all centers of unpaid assignments
and pad with points of zero residual weight to $4-h$ deleted
points. No unpaid assignment has any weight left at its
center. At least one prescription disappears, since the
rows cover every point. Hit the remaining rows and exceptions
on the surviving points. Paid names can only meet demand
already deducted, and unpaid assigned names cannot occur
on stable sites. The other six names must supply one plus
the remaining weights. The [short-cycle prices](Nineteen-Cycles.md#six-remaining-names)
give a contradiction in each case.

| $h$ | Length | Units left | Minimum needed |
|---:|---:|---:|---:|
| 0 | 12 | 4 | 7 |
| 1 | 13 | 3 | 7 |
| 2 | 14 | 2 | 7 |

These prices use the original at-most-one-double hypothesis.
The construction can choose its cycle after fixing the centers
and seeing exactly which points remain.

## Exception lists

Below 900 members we only charge size. For any larger family
including size 900 there is a transversal pair $x,y$ by the
[bound $T_0(16)=879$](five.md#normalization-and-capacities).
Take the more frequent endpoint $x$ as center. If there are
$g$ exceptions, all contain $y$. Let $D$ count the four-sets
off $x$ disjoint from at least one exception. Then
$$
 K(g,10,4)\le D\le\min(1365-|F|+g,\ 1001-g).
$$
Here $K$ is the Kruskal–Katona shadow bound on the four-shadow
of $g$ ten-sets. The first upper bound counts forbidden sites
through $x$. For the second, the $D$ four-sets all avoid $y$
and at least $g$ of the $\binom{14}4=1001$ four-sets avoiding
both endpoints occur with $x$, by the choice of endpoint.
We have $g\ge1$ by the nonstar condition.

At size at least 900, the possible lengths from this inequality
are 1 through 66 and 250 through 286. Use the
[two-point shadow test](thirteen.md#forcing-two-or-three-frequent-points)
to force three common points at lengths 15 through 66 and
two at 250 through 286. In the latter range a site through
$x$ avoiding the two common points would leave at most
$\binom{13}3-\binom93=202$ possible exceptions. Thus the
family lies in the triangle on $x$ and these two points,
of size at most 936. Hide its exceptions with the opposite
pair. At lengths 3 through 14 the
[greedy prefix test](thirteen.md#small-exception-lists)
gives a triple common to all but at most one exception.
This last conclusion is immediate for $g\le2$.

Above 936 the same shadow inequality gives $g\le12$.
The prefix test now forces a common triple from length three
on, and a four-set in all but at most one exception from
length five on. In particular on **any eleven points** at
most eight exceptions survive. There are at most seven
extensions of a fixed four-set, plus the possible outlier.

## Size bounds and choices of sets to hit

Write $I,Q,D_3,P$ for an individual five-set, a four-set,
a triple and a pair respectively. Two alternatives on a line
allow either list. A missing item may be dropped.

| Type | Condition | Size at most | List |
|---|---|---:|---|
| H | Above 936, $g=1$ | 1156 | $I$ |
| J | Above 936, two exceptions meeting in four | 1073 | $2I$ or $Q$ |
| B | Above 936, two exceptions meeting in three | 1017 | $2I$ or $D_3$ |
| K | Above 936, two exceptions meeting in at most two | 982 | $2I$ |
| Q | Above 936, $g\ge3$, common four-set | 1046 | $Q$ |
| F | Above 936, $g\ge3$, no common four-set | 999 | $D_3$ |
| M | 900 through 936, triple with at most one outlier | 936 | $D_3+I$ |
| P | 900 through 936, triangle | 936 | $P$ |
| X | Below 900 | 899 | No assignment |

The one-exception bound is $1365-\binom{10}4+1$. Two
exceptions meeting in $t$ cost at least
$2\binom{10}4-\binom{5+t}4$ forbidden four-sets. With
a common four-set and $g\ge3$ the size is at most
$$
             1365-\binom{11}4+\binom{11-g}{4-g}+g\le1046
$$
since a member through $x$ missing the common four-set has
to contain all $g\le11$ tips. Use zero for a negative lower
index.

For type F remove the common triple from the exceptions.
The resulting distinct edges on twelve points have no common
endpoint. At most 117 four-sets meet all the edges. Indeed
if the edges are pairwise intersecting they form a triangle,
giving $3\binom92+9=117$. Otherwise start with two disjoint
edges. Of the $\binom{12}4-2\binom{10}4+\binom84=145$
four-sets meeting both, at least $\binom82$ miss a third
edge. Choose one endpoint of each of the first two outside
the third and extend this pair while avoiding that edge.
Thus the class size is at most $1365-\binom{12}4+117+12=999$.

## Six large classes force three payments

If at least six families exceed 936, choose six of them.
Use [the signed center count](Upper-25-Adaptive.md#the-sum-of-the-smallest-signed-counts)
at eleven, reserving four rows and assigning the fifth row
to any point in it. The six chosen families and four rows
together cost at most
$$
                   6\cdot8+4\cdot7=76<85
$$
losses there. For clarity, if $c_i$ counts these seven
assignments and $d_i=c_i-e_i$, then $\sum_i d_i=3$.
On any eleven points the sum of the $d_i$ is at least $-1$
by the [eleven-point loss theorem](losses-eleven.md#theorem).
Indeed four unassigned families with $(d_i)_+$ stars at
each point would otherwise save a name at weights $(-d_i)_+$
with at most 76 losses. Hence in increasing order $d_{12}\le0$,
since five positive final entries would give total at least
four. The first eleven entries contain every negative entry
and are all nonpositive. At most one unit is unpaid.

Thus the six families alone pay at least three of the four
units. Otherwise protect two units still unpaid by the six
and assign the fifth row outside their support, a contradiction.
Use any three such payments and pay the last unit by a row.
Each of the three lists is covered by two individual sites
or a single triple, taking any triple inside a common four-set
if necessary. All four schedules
$$
                       (2j,4,3-j,0),\qquad 0\le j\le3
$$
in decreasing order of set size succeed. The remaining seven
names contradict Schrijver on sixteen as before.

## The seven-incidence gap

Suppose at most five families exceed 936. Run
`leancap-run python3 -B six_names.py`.
The [checker](six_names.py) enumerates unordered lists of ten
types from the table. For each choice of four assignments try
every indicated list of exceptions, adding four four-sets
before testing the forest schedule. This uses no condition on
how these four-sets meet. The largest sum of size bounds
where no schedule works is
$$
                       3\cdot1156+7\cdot899=9761,
$$
seven below (1). Thus four suitable assignments exist.
At totals of at least 9768 the numbers of scheduled type
lists for two through five large classes are respectively
9, 235, 1,285 and 3,440. The same replay checks the shadow
tests above, visiting 937 prefixes at charge 465 and 151
and 709 prefixes for the two checks at charge 428.
This proves the theorem.

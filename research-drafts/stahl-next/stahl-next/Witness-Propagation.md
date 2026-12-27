# A second pair of rainbow witnesses

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A sharp bound through three inactive partners

Keep the [two active hypotheses](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Assume six-set coverage. In the disjointness graph on the
inactive misses, distinguish the edges admitting
[rainbow witnesses at both ends](Closed-Swaps.md#the-local-obstruction-to-closure).
Consider these two conditions.

1. Every inactive miss has at most three inactive partners.
2. At an inactive miss, two partners on distinguished edges
   cannot differ by a single exchange.

Then **at least 90 sites are missed**. Only the distinguished
edges have to pass the second test. It is enough, for example,
that these edges form a matching, even when the entire inactive
graph has degree three. The number of active partners is arbitrary.

We prove that at a failed crossing with distinguished edge
$C,D$, either all the
replacement colors in the
[exchange theorem](Witnessed-Exchanges.md#at-least-ninety-six-misses)
hold or a second distinguished edge violates condition 2.
In the former case a failed crossing gives a colored exchange,
so fewer than 90 misses are impossible by that theorem. Thus
below 90 there are no failed crossings. The
[closed-cycle and weighted cube proof](Witnessed-Exchanges.md#a-sharp-bound-allowing-arbitrary-inactive-palettes)
then finishes the argument. Its graph assumptions are used
only to rule out failed crossings.

## The two sets of good witnesses

At a failed crossing, write $C,D$ for its inactive pair
and $j,k$ for the unused points. We have witnesses $s_0\in C$, $y_0\in D$ and the colors
on $C+j,D+j$ can both be chosen to be 2, those on $C+k,D+k$
to be 3, those on $D+s_0,C+y_0$ to be 1. This holds at a
failed crossing by [the indicated representatives](Witnessed-Exchanges.md#at-a-failed-crossing).

At $D$, let $X\subset C$ consist of the $s$ for which both
$sj,sk$ are labeled. Record the omitted pairs of all inactive
partners of $D$. Besides $jk$ there are at most two such pairs.
On every unrecorded blank pair the incident label sets are
equal singletons by the first active hypothesis at its
opposite miss. Each $r\notin X$ needs a recorded pair $jr$
or $kr$. Indeed, if $jr$ is blank but unrecorded, its two
label sets are $\{3\}$ using the edge at $s_0$. Hence $kr$
is blank and must be recorded since $k$ sees label 2.
The reverse case is identical. Thus $|X|\ge3$.

All $s\in X$ have color 1 on $D+s$. To see this, the graph
of unrecorded pairs on $X$ is connected, since it omits at
most $2-(5-|X|)=|X|-3$ pairs. Starting at $s_0$ propagate
color 1 by the [connectedness argument](Witnessed-Exchanges.md#a-connectedness-test-in-place-of-degree-one).
Consequently $C-s+j,C-s+k$ have colors $2,3$ for $s\in X$.
Similarly there is $Y\subset D$ of size at least three with
$D-y+j,D-y+k$ colored $2,3$ for $y\in Y$.

## A missing witness forces another distinguished edge

Suppose $r\in C\setminus X$. By symmetry take $jr$ recorded,
so $P=C-r+k$ is an inactive miss. Choose $s\in X$ with $rs$
unrecorded. This is possible since there are at most two
recorded pairs besides $jk$. Then $rs$ is labeled, since the
label set at $s$ contains both 2 and 3.

For $y\in Y$, the site $D-y+r$ cannot have color 1. Otherwise
the witnesses $D-y+r,D-y+j,D-y+k$ make $C-r+y$ a miss and
active. Its exterior colors on $r,j,k$ are $1,2,3$. But on
deleting $y$ it can be replaced by $r$ to give $C$, and by
$k$ to give $P$, both missed. This contradicts the second
active hypothesis.

In fact $D-y+r$ is colored for at least one $y\in Y$.
Otherwise all pairs $jy$ at $P$ are blank. The label set
at $j$ there is the palette of $D+r$, while that at $y$
contains 2 from the label of $ry$ given by $D-y+j$.
At least one of these blank pairs must face an active miss,
since $P$ already has the inactive partner $D$ and $|Y|\ge3$.
Thus the palette of $D+r$ is $\{2\}$. The pair $kr$ at $D$
is then blank, since a labeled triangle on $k,r,s$ would
be rainbow. Its opposite $P'=C-r+j$ is inactive since
the label set at $k$ contains 2 and that at $r$ avoids 2.
But now at $P'$ each blank pair $ky$ has label set $\{2\}$
at $k$ and a label 3 at $y$, from $D-y+k$. All of them face
inactive partners, giving at least four together with $D$.
This contradiction proves the assertion.

Choose $y$ with $D-y+r$ colored. Interchanging $j,k$ and
colors 2 and 3 if necessary, its color is 3. With this
naming $jr$ is necessarily blank at $D$, by the triangle
$j,r,s$, and its opposite $P=C-r+k$ inactive since $j$
sees 3 and $r$ avoids 3. The edge $D,P$ is distinguished.

* At $D$ use $s$, with colors $2,3,1$ on $j,r,s$.
* At $P$ use $y$. The labels on $ry$ and $jy$ are 2 and 3
  from $D-y+j,D-y+r$, so $P+y$ uses 1. The set $P+r=C+k$
  shows 3, and $P+j$ shows 2 from $C-r-s+j+k$, the label
  of $rs$ at $D$.

The two distinguished partners $C,P$ of $D$ differ by one
exchange. This proves the required contradiction, and the
other side of $C,D$ works identically.

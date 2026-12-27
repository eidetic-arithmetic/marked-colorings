# A color that splits off from a mixed component

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## Result

Partially color the five-sets on twelve points with three
colors, different on disjoint sets. Assume at most 89
misses and the [exterior hypothesis](Effective-Links.md#a-list-theorem-without-a-swap-condition)
at each active miss. Join active misses by effective
exchanges on all faces. Call a component $J$ mixed if
some common exterior point changes its exterior color
across an exchange.

Suppose in a mixed component there is a color, say 3,
such that **no change at a common exterior point enters
or leaves color 3**. Let $S$ be the union of the exterior
classes of color 3 in $J$, and $R$ the intersection of
the members of $J$.

* The exterior class of color 3 varies independently of
  the other two exterior classes. In particular its size
  $s$ is constant.
* If this class varies and $s\ge2$, then **every member
  of $J$ contains at least two points outside $S\cup R$**.

Thus even with no common point in the component, varying
a nonsingleton class independently rules out mixing on
a single remaining point.

## Independent exchanges

We first prove the product assertion for $k$-sets on
$2k+2$ points, without a bound on the number of misses.
The exterior assignment at each active site partitions
its complement into three nonempty sets. Write its data
as $(h,K)$, where $h$ is the third class and $K$ is the
ordered pair of the first two classes.

In an effective exchange any change at a common exterior
point involves the color of the exchange by the
[loss argument](Effective-Links.md#proof). Thus an
exchange of color 3 changes only $h$, and every other
exchange changes only $K$. Call these the first and
second kinds, respectively.

Suppose we can make both kinds of move at the same
member $C$, replacing $y$ by $u$ of color 3 and $x$ by
$v$ of color 1, say. The second move has a witness $w$
retaining color 2 at both ends. Use the state at $C$
with representatives $u,v,w$ and opposite set $B$.
This state witnesses both moves, since the first keeps
$v,w$ unchanged and the second keeps $u,w$ unchanged.
Hence $B+y$ has color 3 and $B+x$ color 1. In particular
$x\ne y$. Replacing both representatives at $B$ gives
an active site with an effective exchange to each of
the two neighbors. Its $h$ is that after the first move
and its $K$ that after the second.

Apply this square also with a move reversed. We can
interchange any consecutive moves of different kinds.
From a base member, reach any occurring $h$ using only
moves of the first kind by putting them first in a path.
Likewise reach any occurring $K$ using only moves of
the second kind. Transport the second path along the
first by the squares. This realizes every combination
of $h$ and $K$, so the support $S$ of the third class
is disjoint from the union $W$ of the first two classes.
The remaining points are exactly $R$. Both factors are
connected by their own moves.

## One remaining point

Return to $k=5$. Let $H$ be the family of occurring $h$,
$|S|=s+b$ and $|R|=r$. Suppose $b>0$, $s\ge2$. The
number of points of a member outside $S\cup R$ is constant.
If zero, only the third class could move, contradicting
mixing. If one, then $b+r=4$, $|W|=8-s$ and the members
are exactly
$$
                (S\setminus h)\cup R\cup\{t\},
                \qquad h\in H,\ t\in Z\subseteq W .
$$
At fixed $h$ we have a single component on the face
$(S\setminus h)\cup R$. Indeed the second moves connect
it, and every first move keeps $t$ unchanged and removes
a point of $S$.

Use the [list theorem](Effective-Links.md#a-list-theorem-without-a-swap-condition)
on this face. Outside $Z$, the points of $W$ have fixed
classes $P,Q$ of colors 1 and 2. Write $a=|P|$, $c=|Q|$
with $a\ge c$, and $n=|Z|$. On $Z$ we have a complete
graph with the pair $tv$ colored by the exterior color
of $v$ at the member indexed by $t$. Its two colors
must both occur since the component is mixed. Thus
$n\ge3$. Write $P_t,Q_t$ for $P,Q$ enlarged by the
corresponding neighbors of $t$. All these data are
independent of $h$.

For every $t\in Z$, $x\in P_t$, $y\in Q_t$, put
$L=W\setminus\{t,x,y\}$. Collect the $L$ in $\Lambda$
and the $L+x,L+y$ in $F_1,F_2$, respectively. Then
$$
          d=|\Lambda|=\frac{\sum_t |P_t||Q_t|+nac}{2}.
$$
Indeed at fixed $h$ the opposite sets are $D\cup L$ for
$D=h-u$, $u\in h$. The state count (2) in the list
theorem gives $sd$ after including the third class.

Let $\partial H$ consist of all such $D$, and $G$ of
the $s$-sets in $S$ outside $H$ containing some such $D$.
Write $f,\ell,g$ for the sizes of $H,\partial H,G$.
Every union in $H+\Lambda$ has color 3 and every union
in $\partial H+F_i$ has color $i$. The following misses
are forced. A profile lists the counts in $S,W,R$.

| Sites | Profile | Number |
|---|---|---:|
| Members of $J$ | $(b,1,r)$ | $nf$ |
| $G+\Lambda$ | $(s,5-s,0)$ | $gd$ |
| $D\cup(W\setminus\{x,y\})$, $D\in\partial H,x\in P,y\in Q$ | $(s-1,6-s,0)$ | $\ell ac$ |
| $D\cup L+v$, $D\in\partial H,L\in\Lambda,v\in R$ | $(s-1,5-s,1)$ | $r\ell d$ |

For the second row, a colored extension of $B=D\cup L$
by $v\in S-h$ forces an effective exchange removing $v$.
This can only change the third class and gives $D+v\in H$.
The third row uses the list theorem with all representatives
external. The last row follows since no exchange removes
a point of $R$. Take the maximum at repeated profiles.

## Finite reductions

The function `parameters` in [separated_factor.py](separated_factor.py)
uses the following steps.

1. For each $s=2,3,4,5$ and $1\le b\le4$ take the
   [connected family bounds](Component-Certificate.md#the-block-sizes)
   on $f,\ell,g$ from `options`. They apply to $H$, a
   connected family of $s$-sets covering $S$.
2. Use every $n\ge3$ and $a\ge c\ge0$ of sum $n+a+c=8-s$.
   Sort the vertices by their degrees in color 1. Reject
   constant graphs, empty exterior classes and totals
   above 89 in the table. Fill in the pair colors with
   these degrees by [the local graph search](Large-Links.md#enumerating-the-local-colorings).
   Require connectivity by effective edges. Minimize the
   word of profiles and edge colors, allowing only vertex
   permutations and swaps of the first two colors when
   $a=c$. A sentinel $-1$ in the third slot of the symmetry
   test keeps that color fixed.
3. If $\Lambda$ contains two disjoint sets, $H$ must
   intersect. For $b\ge s$ use Erdős–Ko–Rado to require
   $f\le\binom{s+b-1}{s-1}$. For $s=2,3$ the shadow
   $\partial H$ contains disjoint members by taking two
   adjacent sets of $H$. Thus each $F_i$ must intersect.

Here are all surviving graphs, coding colors 1 and 2 by
0 and 1 in lexicographic pair order.

| $s$ | $n$ | $a$ | Word |
|---:|---:|---:|---|
| 2 | 3 | 3 | 110 |
| 2 | 4 | 2 | 111000 |
| 2 | 5 | 1 | 1111000000 |
| 4 | 3 | 1 | 110 |
| 4 | 4 | 0 | 101100 |

At $s=4$ some $F_i$ has disjoint members in both rows.
Hence $\partial H$ intersects and any two sets of $H$
meet in at least three points. They all lie in a common
five-set or contain a common triple. Indeed take two
of them. A set extending outside their union must contain
their intersection and then every set inside their union
must contain this triple as well. If $b\ge2$, covering
$S$ requires the common triple and all $b+1$ choices of
the fourth point. Thus $f=b+1$, $\ell=1+3(b+1)$ and
$g=3\binom{b+1}2$. The parameter check leaves only
$b\ge3$ or $(b,f,n)=(1,2,3)$. At $b=3$ the table now
gives at least $12+54+39=105$ misses, and at $b=4$ the
second row alone gives at least 90. Only the two adjacent
four-sets at $b=1$ need a further test.

## Complementary triples

At $s=2$ put $T=S\cup R$, of size six. View $H$ as a
graph on $T$ of support size $v=2+b$. Since $c=0$,
the table gives exactly
$$
             nf+d\left(15-f-\binom{6-v}2\right)
$$
distinct forced misses. They use four or two points of
$T$. In the second term the pair in $T$ can be any
nonedge touching the support.

Take an unordered split $T=E\sqcup E'$ into triples
each containing an edge of $H$. Let $\mathcal P$ consist
of the pairs $z$ in $W$ admitting both a disjoint member
of $F_2$ and a disjoint member of $\Lambda$. At $E\cup z$
color 3 is impossible by the edge in $E'$ together with
the latter member, and color 2 is impossible by one end
of this edge together with the former. The same holds
at $E'\cup z$. Thus each disjointness edge between two
copies of $\mathcal P$ forces at least one miss among its
two corresponding sites. The function `match` finds at
least ten independent edges by augmenting paths for
each of the three rows ($|\mathcal P|=10,11,11$).
This adds **ten misses per split**, all using three
points of $T$ and unique to that split.

The function `pair_graph` tries all subsets of the 15
pairs with allowed $(b,f)$, counting the splits by the
two induced edge masks. Only $n=3$ survives, with $H$
intersecting. Thus $H$ is a triangle or a star with
two through five edges.

## The six tests

Use the prescribed colors and misses above for each
remaining shape. In all six cases $n=3$, $c=0$, so
there is no miss required by the external-transversal
row. The function `geometry` uses the first $8-s$
points for $W$, the first three of those for $Z$, and
the remaining $s+4$ points for the graph or four-sets
and the common points $R$.

Use the [activity test](Large-Links.md#the-remaining-test)
at every forced opposite miss $D=B+v$ outside the member
set. Require a proper partial coloring with at most
89 misses. A rainbow forces activity. Activity requires
an exterior assignment avoiding the incident labels
and labels at every pair of distinct assignments. Each
representative $w$ giving $B+w$ of color $i$ prescribes
$i$ at $w$ if active, by the opposite palette of $D+w$.
Even without activity the incident labels avoid $i$,
so a fully labeled triangle on points with three distinct
prescribed colors forces activity.

Use a word of the activity indicators at those opposite
misses followed by the miss indicators at unprescribed
sites one exchange from a member. Compare lexicographically
against the word after every transposition preserving
the prescribed colors and misses and the member family.
These comparisons preserve a minimum on the orbit.
Indeed the activity indicators can be taken to be the
actual activities. The representative constraints are
consequences of the prescribed colors, and every state
used in the test can be recognized by its member and
its three distinct prescribed colors at the opposite set.

Replay with CaDiCaL and the independent ordered RUP
checker [square_rup.cpp](square_rup.cpp).

~~~sh
g++ -std=c++17 -O3 -Wall -Wextra square_rup.cpp -o /tmp/square_rup
leancap-run python3 -B separated_factor.py --checker /tmp/square_rup
~~~

| $H$ | Forced misses | Variables | Clauses | Verified inferences |
|---|---:|---:|---:|---:|
| Two adjacent four-sets | 78 | 8678 | 75390 | 3952 |
| Four-edge star | 89 | 6820 | 69334 | 4335 |
| Five-edge star | 85 | 8609 | 71661 | 4137 |
| Three-edge star | 86 | 7813 | 71650 | 1817 |
| Triangle | 72 | 9253 | 77100 | 50719 |
| Two-edge star | 76 | 8754 | 75973 | 9618 |

Every formula gives a contradiction, completing the proof.

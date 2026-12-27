# Hitting triples with a shared point

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Let green, red and blue be three intersecting families of five-sets
on twelve unmarked points. Suppose green has a hitting triple $I$
such that each four-set outside it has at most one green extension
into it. Suppose red has such a triple $J$. The following lower
bounds hold for the number of uncovered sets.

| $\#(I\cap J)$ | Lower bound | Proof |
|---|---|---|
| 0 | 90 | [Two disjoint triples](Two-Triples.md#the-sharp-loss) |
| 1 | 100 | [Seven ordinary points](#seven-ordinary-points) |
| 2 | 105 | [Eight ordinary points](#eight-ordinary-points) |
| 3 | 126 | [Nine ordinary points](#nine-ordinary-points) |

The first line is sharp. Thus 90 is sharp without prescribing
how the triples meet. In particular, if two colors each have a
transversal pair and a common point among their double traces,
**the locations of these points and pairs are immaterial**.
Form each triple from the pair and the common point. If there
are no double traces, use any third point.

Keep only one color at each covered site. Write $D=I\cup J$,
$V$ for the ordinary points outside $D$, and $+$ for disjoint
union.

## Nine ordinary points

For each ordinary four-set $P$ take its three extensions into
$D$ and the ordinary five-set $V\setminus P$. The latter can use
only blue, precluding blue at all three extensions. At most two
extensions can use green or red, so each group loses a site.

## Eight ordinary points

For each complementary split of $V$ into four-sets $P,P'$ take
their eight extensions into $D$. On either side at most one
green and one red are possible. If blue occurs on both sides it
uses the same single index on both. Thus every split loses at
least two. At loss two some side, say $P$, uses both green and
red. Indeed when blue occurs on just one side the other side must
cover two extensions. When it occurs on both, each covers three.

Choose one such $P$ per two-loss split, say $t$ choices in total.
For every triple $Q\subset P'$ take its six extensions by pairs in
$D$, and $V\setminus Q$. The latter can use only blue. If it
does, the extension using the two indices outside the green and
red indices of $P$ has no possible color. Thus every such block
loses at least one. The shadow of the $t$ distinct $P'$ has size
at least $t$ by Kruskal–Katona, since $t\le\binom74$ and on
seven points each triple lies in four four-sets. The loss is
at least $3\cdot35-t+t=105$.

## Seven ordinary points

Here $D$ has five points. Use 35 groups of 15 sites, indexed by
ordinary triples $P$. Write $c(P)$ for the losses in the group
$$
   X_P(A)=P+A\quad(A\in\binom D2),\qquad
   S_P(i)=(V\setminus P)+i\quad(i\in D),
$$
and $b(P)$ for the number of blue sites among the ten $X_P$.
Also use 21 blocks, one per ordinary pair $Q$, consisting of
$$
              Q+T\quad(T\in\binom D3),\qquad V\setminus Q .
$$
The groups and blocks together account for 756 distinct sites.

### Local implications

For disjoint ordinary triples $P,P'$ with $c(P)\le2$ we have

1. $c(P')\ge3$.
2. If $c(P')=3$, then $b(P')\ge3$, and **each** of the three
   blocks indexed by pairs $Q\subset P'$ loses at least one site.
3. If $c(P)\le1$ and $c(P)+c(P')\le5$, then $b(P')\ge5$.

We give the [finite check](overlapping_triples.cpp) below.
One more implication uses just the ten pairs of $D$. Two disjoint
ordinary triples cannot have $b\ge5$ on one and $b\ge3$ on the
other. Indeed, at most four pairs meet three given distinct pairs
on five points. For three edges sharing a vertex, a hitting pair
must contain that vertex. For a triangle it must be inside the
triangle, and if two edges are disjoint there are just four ways
to meet those two.

### Three thresholds for the losses

Write $N(F)$ for the triples disjoint from at least one member
of a family $F$ on $V$, and $\partial F$ for its pair shadow.
For $t=1,2,3$ put
$$
 F_t=\{P:c(P)\le3-t\},\qquad N_t=N(F_t),\qquad
 H_t=\{P'\in N_t:c(P')<3+t\}.
$$
Each $F_t$ is intersecting by the first implication. Every
$H_1$ member has cost three, so all blocks in $\partial H_1$
lose a site. For $t=2,3$ each member of $H_t$ has at least five
blue pairs by the third implication. Consequently $H_2,H_3$
are intersecting, and every member of $H_2$ meets every member
of $H_1$.

The groups cost at least
$$
             105-\sum_{t=1}^3 |F_t|+\sum_{t=1}^3 |N_t\setminus H_t|.
$$
Indeed a group below three is counted at each level of its
saving, and one above three can be charged at most its excess.
Thus it suffices to prove
$$
\begin{aligned}
 D_1+D_2&\le0, & D_3&\le5,\\
 D_1&=|F_1|-|N_1|+|H_1|-|\partial H_1|,\\
 D_t&=|F_t|-|N_t|+|H_t| &&(t=2,3).
\end{aligned}
$$

### A bound for disjointness neighborhoods

Here is a small enumeration on seven points. Record
$(f,n,\epsilon)$ for each nonempty intersecting family $F$ of
triples, where $f=|F|$, $n=|N(F)|$ and $\epsilon$ records whether
all members contain a common point. We use the following facts
checked in the program.

* $f\le15$, and $f\le13$ if $\epsilon=0$. Also $n\ge f+3$.
* $f-n+\min(n,r)\le5$ for $r=10$ if $\epsilon=1$ and $r=13$
  otherwise.

For any intersecting $H\subset N(F)$ it follows that
$f-n+|H|\le5$. If $\epsilon=1$ then $H$ lies on six points
and contains at most one triple per complementary pair there.
If $\epsilon=0$ the second fact applies unless $|H|\ge14$.
In this last case $H$ has a common point $v$ and contains all
but at most one triple through $v$. Since $F$ avoids $H$ as a
list, at least $f-1$ members of $F$ omit $v$. Their complements
within the six remaining points give $f-1$ distinct members of
$N(F)\setminus H$, or more. This proves the bound for both
$D_2$ and $D_3$. Empty families give zero.

Now take $F=F_1$ nonempty, $z=|H_1|$, $h=|H_2|$. Write
$K_j(m)$ for the Kruskal–Katona minimum shadow size of $m$
distinct $j$-sets. We have
$$
 z+K_4(h)\le35,\qquad z+h\le20\quad\text{if }\epsilon=1.
$$
Indeed $N(H_2)$ contains the shadow of the complementary
four-sets, and avoids $H_1$. In the second case both families
$H_1,H_2$ lie on the same six points, where the complements of
$H_2$ avoid $H_1$. Finally
$$
 D_1+D_2\le
   f-n+z-K_3(z)+\min(5,f,\max(0,h-3))\le0 .
$$
The first inequality uses $|F_2|\le f$ and, for $F_2$ nonempty,
$|N_2|\ge |F_2|+3$. The second is checked for the 106 recorded
types and $0\le z\le n$, $0\le h\le15$ satisfying the two
displayed constraints. This proves the claimed 100.

## Replaying the checks

In the local calculation label $D$ from zero through four with
$I=\{0,1,4\},J=\{2,3,4\}$. Generate the two arrays $X,S$
allowing blanks and imposing the hitting and extension conditions
within each array. For each $X$ try all $S$, forbidding the color
of $X(A)$ at $S(i)$ if $i\notin A$. Group $X$ by the minimum
possible loss, ignoring minima above five. Compare two arrays
with first minimum at most two and sum of minima at most five.
They must avoid equal nonzero colors on disjoint index pairs.
The second minimum is always at least three, and its blue count
is at least three, increasing to five if the first minimum is at
most one. This proves the cost and blue conclusions even for
nonminimal choices of $S$.

If $c(P')=3$, its minimum is three, so retain **all** minimizing
$S_{P'}$. Suppose a block $Q\subset P'$ were full. Its ordinary
five-set would be blue, so $Q+T$ must be green or red. Remove
the colors on $X_P(D\setminus T)$ and all $S_{P'}(i)$ with
$i\notin T$ by disjointness. In every case a palette is empty,
or two sites meeting $I$ once are forced green, or two meeting
$J$ once are forced red. The sites meeting $I$ once share
$Q+(D\setminus I)$, and similarly for $J$, giving the contradiction.

For the global calculation, relabel a nonempty intersecting family
to include the first triple. Append any remaining triple in
increasing order, excluding all its neighbors from later choices.
Keep the union of neighborhoods and the intersection of members.
The function `shadow` uses the binomial expansion in Kruskal–Katona.

```sh
g++ -O3 -std=c++17 -Wall overlapping_triples.cpp -o /tmp/overlapping_triples
leancap-run /tmp/overlapping_triples
```

```text
2 44 286 2580 16156 51469 grids by minimum loss
9714 compatible pairs, 19308 block checks
277714 intersecting families, 106 types
```

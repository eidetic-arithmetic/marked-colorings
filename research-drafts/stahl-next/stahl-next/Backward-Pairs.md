# A first saving forces an order on the pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A smaller quadratic bound

Write $w_x=1+e_x$ for positive integral point weights and
$w(S)=\sum_{x\in S} w_x$. Take $w([n])-2k+1$ intersecting
families of $k$-sets, with repetitions allowed. At each $k$-set
$S$ count the shortfall below $w(S)-k+1=1+e(S)$, clipped at
zero, and write $L$ for the sum. Write $c(T)$ for the number of
families all of whose members meet $T$.

**Theorem.** For all sufficiently large $k$, assume
$$
    c(T)<w(T)\qquad(1\le |T|\le n-2k).                 \tag{1}
$$
Then
$$
      n\ge\frac{k^2}{1-320/\log k}
        \quad\Longrightarrow\quad
      L\ge \left(\frac{8n}{k\log k}\right)^k .          \tag{2}
$$

**Consequences.** The first order at which Stahl's formula fails
in rank $k$, if any, is **at most $(1+O(1/\log k))k^2$**.
This holds for arbitrary weights and base demands by
[completion and descent](Stahl-Five.md#one-demand-suffices).
More generally, for any integer $0\le b\le 4^k$, if $L\le b$ is
possible with any marks, it is possible below the threshold in
(2). Indeed a least order satisfies (1). Otherwise restrict off
$T$ and drop $w(T)$ names that disappear there, preserving the
demands and losing at most the same number of incidences.
The same restriction works when the marks must fit under a given
list by injection. At $2k$ points with zero marks the matching
already gives $L=\binom{2k}k/2$. Thus this is also an order
bound for attaining the universal minimum loss, **without**
assuming any case of Stahl's conjecture.

The [nonstar argument alone](Weighted-Nonstars.md#a-weighted-nonstar-bound)
gives leading constant two, sharp for that test. Here we use
(1) to choose witnesses in a common order. In the language of the
[ordinary center graph](center-graph.md#the-graph-of-ordinary-hiltonmilner-centers)
a directed cycle could erase all of its colors. We allow all
the exceptions at a center to vary, allow positive weights,
and select one useful exception only when processing a point.
A random greedy procedure then pays at most $k$ blocked points
per choice.

## The colors that need a second point

Suppose (2) fails, and put
$$
       p=\frac{k\log k}{16n},\qquad K=\frac{k}{p}
          =\frac{16n}{\log k}.
$$
Thus $Lp^k<2^{-k}$. As long as a color has a common point $x$,
remove it and decrease $e_x$ by one. By (1) at $\{x\}$ this is
possible, even for an unused name. For a set $T$ containing $x$
its count decreases with its weight, while elsewhere $w(T)$
is unchanged. Hence (1) persists, and loss cannot increase.
Use the same letters after all removals, and put
$$
           W=\sum_x e_x,\qquad M=n-2k+1+W.
$$
All $M$ classes are now nonstars. By the
[Hilton–Milner estimates](Weighted-Nonstars.md#a-decomposition-and-two-probability-estimates)
we have $M\le4n$. Indeed $L<\frac12\binom nk$ for large $k$.
The [second estimate](Weighted-Nonstars.md#where-to-look-for-a-counterexample)
gives $n/(2k)+W\le(n+W)k^2/n$, hence $n\le2k^3$.

Use the [same decomposition](Weighted-Nonstars.md#a-decomposition-and-two-probability-estimates)
with $R=\lfloor k^{1/3}\rfloor$. In a centered class, a member
through the center meets **any** chosen member avoiding the
center. Other memberships are covered by the exceptional event
for that class. The remaining classes have all memberships
accounted for by exceptional events or by a list of at most
$MR^2$ pairs in total. Let $P(S)$ count occurrences of pairs in
this last list.

In a product sample with probabilities at most $p$, with
probability $1-o(1)$ all of the following hold.

* No exceptional event occurs, by $M\exp(-k^{1/6})=o(1)$.
* No $k$-set of positive loss is contained, by $Lp^k=o(1)$.
* At most $k/\log k$ pairs on the list occur, since
  $MR^2p^2=O(k^{2/3}\log^2 k)=o(k/\log k)$.

All three statements pass to subsets of the sample.
The estimates are uniform in the weights.

## Most centers have at most one unpaid color

Let $r_x$ count the colors centered at $x$. Write
$$
   h_x=(r_x-e_x)_+,\quad Z=\{x:h_x=0\},\quad
   D=\sum_{x\in Z}(1+e_x-r_x).
$$
The sum of the $h_x$ is at most $n+D$ by the budget. More
precisely,
$$
      \sum_{x:h_x\ge2}(h_x-1)
          =\sum_x(r_x-1-e_x)+D\le D-2k+1.
                                                        \tag{3}
$$
First $|Z|<2K$. Otherwise sample $Z$ at rate $p$. With high
probability at least $3k/2$ points occur, and the three good
properties above hold. Delete one endpoint of each listed pair
present. Any $k$ remaining points receive at most $e(S)$ colors,
a contradiction.

Sample now at rate $p/4$ on $Z$ and $q=2k/n$ on its complement.
On success, defined by obtaining at most $k$ points of $Z$
and at least $k$ outside, extend all sampled points of $Z$
to a $k$-set $S$ inside the sample by a fixed rule. Conditional
on sampling any one $x\in Z$ the probability of success is
$1-o(1)$, by $|Z|<2K=o(n)$ and the binomial tail bounds.
On success,
$$
 \sum_{x\in S\cap Z}(1+e_x-r_x)
 \ \le\ k-1+\sum_{x\in S\setminus Z}h_x+P(S)+J(S)+L(S).
$$
Here $J(S)$ counts exceptional events and $L(S)$ is the loss
at $S$. This follows by bounding the supply at centers by
$\sum_{x\in S}r_x$ and using the other payments. Take expectations
on success, bounding occurrences on the right by the entire
sample. We obtain
$$
     (p/4)(1-o(1))D
      \le k+q(n+D)+MR^2p^2+M\exp(-k^{1/6})+Lp^k .
$$
As $q/p=2K/n=o(1)$, this gives $D\le(12+o(1))K$.

## Choosing witnesses in reverse order

Discard the at most $13K$ points with $h_x\ge2$ by (3), and
if necessary discard more points to leave at most $n-2k$.
There remain at least $n-13K$ points since $2k\le13K$.
Call their set $V$.

Order $V$ by repeatedly taking a point out of the set $T$
still to be ordered. If there is a point with $h_x=0$ take it.
Otherwise each $x\in T$ has $r_x=e_x+1=w_x$. The colors assigned
to these centers are distinct and number $w(T)$. By (1) one
of them has a member **disjoint from all of $T$**. Choose
that color and member, and take its center $x$ next. Reserve
the other $e_x$ colors at $x$. For $h_x=0$ reserve all its
centered colors.

At $x$ with $h_x=1$, direct an edge to each point of the chosen
member that belongs to $V$. All these edges point to **earlier**
vertices. There are at most $k$ outgoing edges per point,
and any $k$-set of $V$ containing $x$ in the chosen class
contains one of its outgoing edges. The order and all choices
are fixed before sampling.

## Sampling an independent set

Sample $V$ at rate $p$, reading the coins in reverse order.
Whenever an available point is sampled, keep it and make all
its outgoing neighbors unavailable. At discarded or unavailable
points there is no need to read a coin. The kept set is independent.
With probability $1-o(1)$ it has at least
$$
                    t=k+\lceil 2k/\log k\rceil
$$
points. Indeed, with fewer than $t$ successes at least
$$
      |V|-kt\ \ge\ n-13K-k^2-2k^2/\log k-k\ \ge\ 5K
$$
coins must have been read, since $n-k^2\ge20K$. Coins read on
available points are fresh independent trials. Equivalently
continue the sequence with independent trials if necessary.
The probability of fewer than $t$ successes in the first
$\lfloor 5K\rfloor$ trials tends to zero by the binomial bound.

Expose the unread coins as well. With positive probability
we obtained at least $t$ points and the whole product sample
satisfies the three good properties. Remove one endpoint of
each listed pair present, retaining at least $k$ points. On
any $k$ of them, no unreserved class can pay and the reserved
ones supply at most $e(S)$ in total. This forces a loss, the
contradiction that proves (2).

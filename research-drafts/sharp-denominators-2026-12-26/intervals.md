# Forced overlaps and their prices at every rational slope

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

Fix coprime integers $p,k$ with $k>0$ and $p>2k$. The three circles of
[rings.md](rings.md) allow an arbitrary observation in one cell of the
$1/k$ grid. Reading the check circle at an intermediate vertex moves the
cell. Connecting independent copies at one vertex then removes all the
constraints on the observation at a chosen small excess.

## Theorem 1. Interpolation on the check circle

Let $F$ be connected, and use the graph of [Theorem 4 of rings.md](rings.md#theorem-4-simultaneous-marked-transfer).
For $0\le j<k$ put $Z_{vj}$ at position $-j$ of the check circle at
$v$. At every $(pt:kt)$ coloring of the graph there is a $(3t:t)$
coloring $C$ of $F$ such that, for all $v,w,j$ simultaneously,
$$
|X_w\cap Z_{vj}|=jt+|C_w\cap C_v|.
$$
Every such input coloring lifts. Moreover these equalities of counts
pass, on normalization, to the corresponding real weights under exact
unit coverage. In particular the two sides then read $k E(X_w,Z_{vj})$
and $j+E(w,v)$.

**Proof.** The end positions $-(k-1),0$ of the check circle have sets
$X_v,Y_v$. Use the exchange distance $\rho(A,B)=|A\setminus B|$ on
sets of a common size. At the lower bound every step on a circle has
distance $t$, since the consecutive arcs drop one whole bin. Thus
$\rho(Z_{vj},Y_v)\le jt$ and $\rho(X_v,Z_{vj})\le (k-1-j)t$.
But $X_w$ meets $Y_v$ in $|C_w\cap C_v|$ and meets $X_v$ in exactly
$(k-1)t+|C_w\cap C_v|$. This uses the common left exterior from the
tree tests. The intersection count changes by at most the distance,
so every step is an equality. For real colorings use the finite-slice
decomposition on the face of unit coverage and linearity. $\square$

For example, at $11/5$, the four counts between the first and last
readings differ successively by $t$. Forcing $5/7$ uses $j=3$ and
the input mass $4/7$.

## Theorem 2. A prescribed mass and a complete interval of prices

Let $0\le u\le v$, $v>0$, $\gcd(u,v)=1$, and $L\ge1$. Put
$D(x)=\max(1,\log(x)/\log\log x)$ for large $x$, extended by positive
bounded values at small integers. There exists a connected graph $G$
with $\chi_f=p/k$, two distinct nonadjacent vertices $a,b$, and
maximum degree $O(p)$ even after adding $ab$. It has
$O_{p,k}(D(v)+D(L))$ vertices. The following hold simultaneously.

1. Every optimum gives mass $u/v$ to classes containing both marks.
   Every vertex has unit coverage.
2. Write $m_s=\lceil ps/k\rceil$. The unmarked minimum at every fold
   $s>0$ is $m_s+\mathbf 1_{\{k\mid s,\ v\nmid s\}}$.
3. For every $1\le s\le kL$ and $0\le z\le s$ the exact price of
   $z$ shared symbols is
   $$
       m_s+\mathbf 1_{\{k\mid s,\ vz\ne us\}}.
   $$
   In particular *all* the counts are free between grid points.
4. For $u>0$ adding $ab$ raises $\chi_f$ by at most $1/(kL)$.
   Its new reduced denominator is at least $L$.

**Proof.** Write $ku/v=j+x$ with $0\le j<k$ integral and
$x=c/d\in[0,1]$ reduced, using $j=k-1$ at the right endpoint.
Then $d\mid v$ and $d\mid t$ exactly when $v\mid kt$.
Take a base-three forcing graph for $x$ with its complete interval
through $\max(d,L)$, as in [horizon.md](horizon.md). Its unmarked price
is $3t$ when $d\mid t$ and $3t+1$ otherwise. Apply the three circles
with readings $X_w,Z_{vj}$ of Theorem 1, where the index $v$ on $Z$
denotes the old second mark. This gives the desired tight counts and
the entire unmarked price sequence, by [rings.md](rings.md).

We use two kinds of additional graph with a pair of terminals. Each
has an optimal coloring at every multiple of $k$ and forces equality
of its two sets at the lower bound. They can be used in series by
identifying the second terminal with the next first terminal. The
unmarked price is the maximum of the individual prices, since
permuting the symbols aligns the shared set. Every vertex remains
covered exactly at the lower bound, and equality of the two sets there
preserves every marked count. The same facts hold on the real face by
decomposition, or by restriction to the blocks.

* **Moving up to $t$ symbols.** Take a base-three forcing graph for
  mass one with the complete interval through $L$. After the three-circle
  construction read the two *left* marks $X_w,X_v$. They agree at the
  lower bound. With $s=kt+r$, $0\le r<k$, take $n=pt+a$ where $a=1$
  for $r=0$ and $a=\lceil pr/k\rceil$ otherwise. At $0\le t\le L$
  every distance $0,\ldots,t$ occurs. Indeed choose the old $t$-sets
  at that distance on $3t+1$ symbols. In the balanced lift the raw
  left intervals all have the same exterior, with at least $s-t$
  symbols, and each contains just its own $t$-set in the active
  palette. Fix the same $s-t$ exterior symbols and protect them in
  addition to the $t$-set while trimming each first reading. The
  intersection with position $0$ is still exactly the $t$-set, so
  the check circles extend as before.
* **One further exchange.** Give one vertex of a circle a nonadjacent
  twin with its same neighbors. At the lower bound the two sets agree
  by the neighboring arcs. When $kn>ps$, the balanced circle on $n$
  symbols has some interval with more than $s$ symbols before trimming,
  since its total number of incidences is $kn$. Rotate to put that
  interval at the duplicated vertex. The two copies can keep identical
  $s$-sets or differ by one exchange.

Append $k$ links of each kind in series to the second mark. Each
permitted distance in a link allows any pair of $s$-sets at that
distance, by a permutation of the palette. Starting from any coloring
of the first block at the indicated $n$, exchange symbols towards an
arbitrary target set. We can make up to $kt+k\ge s$ exchanges. Since
$n\ge2s$, targets with every overlap with the first mark exist. This
proves the price formula. The links have the required unmarked price
at every fold, including folds beyond the interval, by lifting the
three-coloring and by ordinary circle coloring. Each shared vertex
belongs to only two blocks, giving the degree bound.

A positive forced mass excludes a coloring at weight $p/k$ after
adding the edge. Disjointness at fold $kL$ gives the upper bound.
If the new value is $c'/d'$, then
$1/(kd')\le c'/d'-p/k\le1/(kL)$. $\square$

## Consequences and sharpness

The order of the size bound is necessary. A fractional optimum has a
common denominator at most $N^{N/2}$, so $v\le N^{N/2}$. At $u>0$
apply the same bound after the edge addition for $L$. At $u=0$,
impose equality of the two sets by identifying the nonadjacent
vertices. Every optimum previously made them disjoint, so the same
argument uses the opposite endpoint of the interval. In particular
the cost remains sharp without the degree restriction.

At every fixed rational value strictly above two there are graphs on
every sufficiently large $N$ vertices for which one edge gives a
positive increase $\exp(-\Theta_{p,k}(N\log N))$. The original mass
can be one. This includes *every* fixed rational strictly between two
and three. Take $\log L$ a sufficiently small positive constant times
$N\log N$ and pad, for example, by a pendant path. Below three the
graphs on both sides are triangle-free for large $N$. For $p=2k+1$
they even have odd girth at least $2k+1$, since an odd cycle on $2h+1$
vertices needs weight at least $2+1/h$.

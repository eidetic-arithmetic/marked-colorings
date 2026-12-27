# Coding on the cells of an advice message

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Sampled entropy](Sampled-Entropy.md) · [Pilot selectors](Pilot-Selectors.md) · [Refreshment](Block-Refreshment.md)

## An estimate without a minimum cell probability

Let $Z$ be $N$ bits on a $d$-cube with Hamming step sizes
at most a fixed $b$. Let $X$ be uniform. An arbitrary
finite message $G(x)$ specifies a subset $I_g$ of input
coordinates for each message value $g$. Write
$$
                 W=(G(X), X_{I_{G(X)}}).
$$
This is side information, free to both encoder and decoder.
The following bound is in terms of costs from steps and
squares. In particular it does not require a lower bound
on $\Pr(W=w)$, even to a fractional power.

Choose $0<p\le1$, $t\ge C_b L$, $L=\log(2N+2d)$.
For each $q\in[p/2,p]$ sample a list $S$ by retaining
each bit independently with probability $q$. Define two
mean costs $A_q,B_q$ [as below](#steps-and-squares-for-the-two-costs),
respectively for ordinary edges and edges to an extra vertex.
Let $\bar A,\bar B$ denote their averages over this interval.
There is a code with conditional entropy at most $2t+1$
given $W$, and mean Hamming error at most
$$
  \boxed{\quad
       C_b'\left(\frac{t}{p}
          +D_2\sqrt{\,e^{-c t}
                     +(L/t)^{3/2}\bar A
                     +\sqrt{L/t}\,\bar B\,}\right),
       \qquad
       D_2^2=\mathbb E D(Z(X),z_0)^2 .
       \quad}                                                     \tag{1}
$$
Here $z_0$ is any fixed fallback string, $D$ denotes Hamming
distance and $c>0$ is absolute. The proof works also with
extra random exterior data supplied to both parties, the
cube uniform given the exterior. Average the two costs and
$D_2^2$ over that law too, and one may use a different $z_0$
for each exterior.

The term with $\bar B$ is a limitation. A message of small
entropy alone need not have small boundary cost. Making
both costs small enough for a power bound with
[the pilot advice](Pilot-Selectors.md#the-gain-on-the-unclean-count)
remains open.

## Steps and squares for the two costs

Fix the sample. For each $g$ fix the coordinates in $I_g$,
and work on the entire remaining cube. On it use the map
$$
              z(x)=
            \begin{cases}
                  Z_S(x),&G(x)=g,\\
                  *,&G(x)\ne g .
            \end{cases}
$$
Make the graph on the occurring values with an edge between
distinct images of cube neighbors. Use a reference orientation
of each edge. Ordinary edges have neither endpoint $*$.
With $D_i=(I-\operatorname{flip}_i)/2$, let $w_i(x)$ be half
the oriented edge from $z(x^i)$ to $z(x)$, zero on stays.
For each square assign
$D_iw_j-D_jw_i$ to one of its corners, the same in both
orders of its directions. Write $C_{ij}$ for the resulting
field with zero at the other corners, and use subscript $e$
for the coefficient on a graph edge. The charge for $e$ is
$$
         \mathbb E_x \left(
            \Big(\sum_i |w_{ie}|^2\Big)^{1/2}
                  +\Big(\sum_{i,j}|C_{ij,e}|^2\Big)^{1/2}
                     \right).
$$
The expectation is on the **whole** remaining cube, including
vertices outside the message cell. Sum over ordinary edges for
$A_q$, or over edges at $*$ for $B_q$. Average over the fixed
coordinates $I_g$ with their **uniform** law, sum over $g$
without further weights and average over $S$. One can choose
assignments separately on each cube for the two bounds.

For example, a square on which the joint list $(G,Z)$
traces stays and immediate reversals costs nothing.
A square contributing to $B_q$ must have a change of $G$
and two adjacent vertices with the same message $g$ but
different sampled patterns. Indeed otherwise the projected
walk consists of stays and excursions from $*$ along single
edges and back. For any fixed square of the original cube
only message values occurring at its four corners can cost
anything, even though the sets $I_g$ vary.

## Tails on the cells

For fixed $g$, fixed input on $I_g$ and fixed sample, let
$\nu$ denote the law of the map $z$ on the full remaining
cube, and put $a=\nu(z\ne *)$. Zero mass cells can be dropped.
For ordinary vertices use $\sigma(v)=\nu(v)/a$. In the graph
with $*$ removed, take
$r=\lfloor c_b t/L\rfloor\ge1$ with $c_b$ sufficiently small
depending on $b$. Balls of radius $3r$ in this graph
have size at most $e^{t/4}$ by the same degree bound as in
[the ordinary flow estimate](Sampled-Entropy.md#rare-patterns-force-mass-on-rare-edges).
Call a vertex common if $\sigma(v)\ge e^{-t}$.

The full cube mass of nonstar vertices having $\sigma(v)\le
e^{-2t}$ within distance $2r$ of any common vertex is at
most $a e^{-3t/4}$, by counting the at most $e^t$ common
vertices. For all other nonstar vertices $v$ farther than
$2r$ from common vertices, use the test on this graph
$$
             \phi_v(u)=(r-d(v,u))_+,\qquad \phi_v(*)=0 ,
$$
where distances between disconnected vertices are infinite.
The ball of radius $r$ about $v$ has full mass at most
$a e^{-3t/4}$. Thus using the
[linear flow](Palette-Flows.md#a-linear-choice-of-real-flows)
$P$ of $w$, with boundary $\delta_{z(x)}-\nu$, at $z(x)=v$
gives
$$
       r(1-e^{-3t/4})\le
          \sum_{e\ \mathrm{ordinary}} |P_e(x)|\mathbf 1_{E_e}
                +r\sum_{e\ni *}|P_e(x)|\mathbf 1_{E_e}.
$$
Here $E_e$ asks that $z(x)$ be ordinary, farther than $2r$
from common vertices and within distance $r$ of some
ordinary endpoint of $e$. Each event has probability at most
$a e^{-3t/4}$.

Use the
[small-set estimate and directional cofill](Sampled-Entropy.md#a-small-set-estimate-with-endpoint-charges)
for each $P_e$. The constant part of the bound using $a$
sums to one upon uniformly averaging over the fixed input
bits and summing over $g$. The remaining terms are exactly
the two kinds of costs above, with the ordinary cost divided
by $r$. We obtain
$$
 \Pr\big\{-\log\Pr(Z_S(X)\mid W,S)\ge 2t\big\}
   \ll_b e^{-c t}+(L/t)^{3/2} A_q+\sqrt{L/t}\,B_q .            \tag{2}
$$
In this notation the inner probability is the conditional
mass of the observed pattern. A zero-dimensional cube has
a point mass whenever the cell occurs, so causes no difficulty.

## Decoding with a truncated entropy

It is useful that (2) is a tail bound. Using a full entropy
bound instead could introduce a large factor from the many
possible messages outside the cutoff.

For a fixed list $S$ let $h_S(X)$ be the negative log
conditional mass of its observed pattern as above. Put
$$
       F(S)=\mathbb E_X\min(2t+1,h_S(X)),\qquad
                     f(q)=\mathbb E_S F(S).
$$
If $h_S\le2t$, send the pattern and predict each unsampled
bit by its conditional majority given that pattern and $W$.
If $h_S>2t$, send one failure symbol and decode to $z_0$.
For each $W$ there are at most $e^{2t}$ nonfailure messages,
so the entropy bound holds for every list.

For $i\notin S$, the increase of $h_S(X)$ upon including
$i$ is minus the log conditional mass of the actual bit
given the present pattern and $W$. It is nonnegative, and
at least $\log 2$ on every mistaken majority prediction.
The truncation leaves at least this much increase on all
such mistakes when $h_S\le 2t$. Thus the expected contribution
to mean error from nonfailure, averaged over the sample,
is at most
$$
      \frac{1}{\log 2}\mathbb E_S
          \sum_{i\notin S}\big(F(S\cup\{i\})-F(S)\big)
                =\frac{1-q}{\log 2}\, f'(q).
$$
The identity follows by differentiating in the individual
inclusion probabilities. On averaging $q$ over $[p/2,p]$
this costs $O(t/p)$ by boundedness of $f$. On failure use
Cauchy–Schwarz and (2), including the choice of $q$ in the
averages. Some deterministic list attains this averaged
bound, giving (1).

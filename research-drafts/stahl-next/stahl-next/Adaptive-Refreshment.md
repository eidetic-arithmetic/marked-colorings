# Refreshment with a selector that sees the whole block

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Exterior selectors](Block-Refreshment.md) · [Pilot lists](Pilot-Selectors.md) · [Simultaneous expansion](Palette-Expansion.md)

## An entropy allowance for the selection

Use the [matching palette and notation](Block-Refreshment.md#a-reduction-to-conditional-coding)
$f,g,Z,Q,J,T,\Delta,n,s$ and a partition into $k$ blocks.
For each block $B$ with exterior bits $E$, the following choices
are allowed. All variables describing choices can depend on the
block.

1. Pick pilot directions $P\subseteq B$ from $E$ alone.
2. Read a finite message $G$ depending on the **entire** input.
   Choose $I\subseteq B\setminus P$ from $(E,X_P,G)$.
   Put $J_B=B\setminus(P\cup I)$.
3. Given $E,X_P,G,X_I$, encode $Z$ by any finite additional
   message $C$. Decode in sum distance using these data and $C$.

Evaluate costs at a uniform $X$. Denote by $D$ the sum over
blocks of the mean decoding errors. Put
$$
 \begin{aligned}
   m_0&=\sum_B\mathbb E|P|,&
   m_1&=\sum_B\mathbb E|I|,\\
   h&=\sum_B H(G\mid E,X_P),&
   H_*&=\sum_B H(C\mid E,X_P,G,X_I)
 \end{aligned}
$$
with entropies in nats. The pilots themselves need no entropy
allowance. For $C_0T\log(2n)\le r\le\sqrt n$, with a sufficiently
large absolute $C_0$, **at least one** of the following holds.
$$
 \begin{gathered}
    \Delta<4r,\\
    k+\sqrt{km_0}+(1+s)\sqrt{(k+h)m_1}
            +\sqrt{sQ(1+h)}+D\ \gtrsim\ r^2/\sqrt n,\\
              1+2h+H_*\ \gtrsim\ r^2/(\sqrt n\,T).               \tag{1}
 \end{gathered}
$$

The second message is charged only on the actual conditional
law. In particular there is no requirement to code all points
sharing the selected input bits if some of those points give
another first message. One cannot assume this conditional law
is uniform on a full cube.

## Why the advice costs at most twice its entropy

Start at uniform $X$. Process the blocks in any fixed order.
From the current $U$ resample $P$ by independent fair bits to
obtain $V$. Read $G(V)$ and choose $I$ as above. Keeping all
other bits fixed, resample $I$ uniformly subject to the same
message $G$, obtaining $W$. Finally read $C(W)$ and resample
$J_B$ uniformly subject to both messages, obtaining $U'$.
Proceed to the next block and write $Y$ for the final point.

All intermediate points are uniform. Indeed the second step
samples within a cell specified by $E,V_P,G,V_{J_B}$, and the
last within one specified by $E,W_P,G,W_I,C$. Each step
preserves the uniform law on every cell. In particular
$$
           \sum_B\mathbb E\|Z(U')-Z(W)\|_1\le2D.                 \tag{2}
$$
To track information let $\ell$ be $|I|\log 2$ minus the log
cardinality of the first resampling cell after reading $G$.
Then
$$
                        \mathbb E\ell\le H(G\mid E,X_P).        \tag{3}
$$
In fact, for fixed exterior and pilot values, the uniform
conditional law after any particular message $g$ has divergence
$-\log\Pr(G=g\mid E,X_P)$ from the fair law on the remaining
block. Split this divergence into its marginal on $J_B$ and
the conditional divergence on $I$, which averages $\ell$.
This split works separately for each $g$, since the index
sets are fixed once $g$ is specified.

In the other order, splitting off $I$ first bounds the mean
entropy loss on $J_B$ by the same message entropy. Further
conditioning there on $C$ adds just $H(C\mid E,X_P,G,X_I)$.
Given $X$ and all earlier output blocks, $U$ is determined.
The new pilot bits have full entropy, the new $I$ bits cost
the loss $\ell$, then the remaining bits cost the loss in
the second split. Indeed $V$ and $G$ are known after drawing
the pilots, and $W$ and $C$ are known after drawing the new
$I$ bits. The chain rule now gives
$$
                         I(X;Y)\le 2h+H_* .                     \tag{4}
$$

## Paying for the motion chosen after inspection

For a pair $u,v$ write
$$
      L(u,v)=\{i:u_i\ne v_i\},\qquad
      R(u,v)=\big(D_f(u,v)-2s|L(u,v)|\big)_+ .
$$
The [path estimate](Predictable-Paths.md#the-adaptive-path-theorem)
on the pilot refreshes gives
$\sum_B\mathbb E R(U,V)\ll k+\sqrt{km_0}$.

For the selected refresh condition on $E,V_P,G,V_{J_B}$.
The old and new $I$ bits are two independent uniform samples
in the same cell. Their joint law has divergence $2\ell$ from
two independent fair lists on these $|I|$ bits. Under the
fair law, $R(V,W)$ has mean at most $2+\pi\sqrt{|I|}$ by
conditioning on the flipped subset and applying the path
estimate. It changes by at most $4s+1$ on changing any one
bit of either list, by the triangle inequality and the exchange
bound. Thus its mean under the cell law is at most
$$
                 2+\pi\sqrt{|I|}+O((1+s)\sqrt{|I|\ell}).
$$
Here and below use the elementary entropy estimate
$\mathbb E_\nu F\le(\log\mathbb E_\mu e^{\lambda F}
+D_{\rm KL}(\nu\Vert\mu))/\lambda$ for $\lambda>0$, by Jensen.
Revealing the independent bits one at a time and applying
Hoeffding's bound to each centered increment gives log moment
at most $\lambda^2|I|(4s+1)^2/4$ after centering under the fair
law. Optimizing gives the displayed cost, including $\ell=0$
by a limit. Consequently by (3)
$$
        \sum_B \mathbb E R(V,W)
                 \ll k+(1+s)\sqrt{m_1(k+h)} .                  \tag{5}
$$

As in [the exterior argument](Block-Refreshment.md#one-pass-through-the-blocks),
on either move $(u,v)$ just priced,
$$
 \langle f(X),Z(u)-Z(v)\rangle
                 \le R(u,v)+2\sum_{i\in L(u,v)}e_i(X).
$$
Each moving direction still has its initial input bit, since
pilots and subsequently selected coordinates are disjoint.
The sum over moves of the last term is at most
$\sum_i e_i(X)+A$ where
$$
      A=\sum_B\sum_{i\in P\cup I}
                     (2[i\in L(U,W)]-1)e_i(X).
$$

To bound $A$ use a reference experiment, conditional on the
initial $X$. At each selected refresh use fair independent
bits even on $I$. Elsewhere use the same transition kernels
as in the actual experiment, extending them arbitrarily on
histories of zero actual probability. The extension must only
update the remaining bits of the current block. In this
experiment the flip indicators of each batch are fair and
independent given the past before drawing the batch. Each
index is used at most once. Thus
$$
        \mathbb E_{\rm ref}(e^{\lambda A}\mid X)
                   \le\exp\left(\frac{\lambda^2}{2}
                                           \sum_i e_i(X)^2\right).
$$
Indeed subtract the corresponding sum of squares in the
exponent as each batch is exposed, using $\cosh z\le e^{z^2/2}$.
The conditional divergence $d_X$ of the actual history from
this reference has mean at most $h$ by the chain rule and (3).
Only the redraws on $I$ contribute. Use the entropy estimate
for $|A|$ with both signs to give
$$
     \mathbb E(|A|\mid X)
          \le\sqrt{2(d_X+\log 2)\sum_i e_i(X)^2},\qquad
     \mathbb E|A|\ll\sqrt{sQ(1+h)} .
$$
The last step uses Cauchy–Schwarz and $e_i\le2s$.

Since $\langle f(X),Z(X)\rangle=\Delta/2+\sum_i e_i(X)$,
telescoping and (2), (5) bound
$\mathbb E(\Delta/2-\langle f(X),Z(Y)\rangle)_+$ by a constant
times the left side of the second inequality in (1).
Apply [the reweighting and information test](Block-Refreshment.md#testing-the-information-bound)
with (4) to prove (1).

## How much accuracy would suffice

Consider the [pilot selectors](Pilot-Selectors.md#the-gain-on-the-unclean-count)
for bounded $s\ge1$, $Q=O(\sqrt n)$ averaged over matchings.
Take $k=\lceil n^{1/100}\rceil$ and $d=\lceil n/k\rceil$.
Those selectors now qualify, with their set $S$ as $P$ and
their $I\setminus S$ as our $I$. In expectation over the choices,
$$
 \begin{aligned}
         m_0&\ll k^2\sqrt n,& m_1&\ll\sqrt n,&
         h&\ll k^{4/3}\log(2n),\\
 \frac1k\sum_B\mathbb E M_B&\ll\sqrt n\,k^{-5/3}\log(2n),&&
 M_B=\mathbb E\left(\sum_{i\in J_B}a_i
                              \ \middle|\ E,X_P,G,X_I\right).
 \end{aligned}
$$
Here $M_B$ counts the mean incidence weight at the unselected
coordinates, even if a flip changes the message.

A sufficient remaining estimate for a power saving is the
following. On these conditional laws, suppose there are codes
of mean entropy $O(n^{9/100})$ per block and mean error at most
$$
      O\left(\sqrt d\left(\frac{1+M_B}{\sqrt d}\right)^\alpha
                              \log^{C_1}(2n)\right)
      \qquad\text{for some fixed }\quad 3/7<\alpha\le1 .
$$
It suffices to have this inequality after averaging both sides.
Then $\Delta=O(n^{1/2-\eta})$ for some $\eta>0$.
Indeed by concavity
$D\ll\sqrt n\, k^{1/2-7\alpha/6}\log^{C_1+1}(2n)$ in expectation.
Choose one matching and partition meeting all the mean upper
bounds to within a constant factor, including $J\ll\sqrt n$
since $a_i\le4s$ and $\mathbb E\sum_i a_i=2Q$. Thus
$T\ll n^{3/8}$, $H_*+2h=O(n^{1/10})$ and the noncoding terms
in the second line of (1) are $O(n^{0.27})$.
Take $r=n^{1/2-\eta}$ with
$0<\eta<\min(1/200,(7\alpha/6-1/2)/200)$.
Only the first alternative in (1) can hold for large $n$.

This identifies a remaining estimate on the cells. The
[sampled entropy bound for cubes](Sampled-Entropy.md#a-coding-estimate-with-unclean-steps)
has a one-third power in its favorable regime and assumes a
uniform cube, so it does not yet imply the estimate above.

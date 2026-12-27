# An antipodal potential from local assignments

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Local fitting](Local-Transfers.md#the-local-estimate) · [Cube operators](Free-Squares.md#a-directional-cofill-with-two-norms)

## Pointwise separation without consistent assignments

Let $f=(f_c)_{c=1}^N$ be signs on the $n$-sets of $2n$ points,
opposite at complements and at Hamming distance at most $2s+1$
on every exchange, with $s\ge0$ integral and $N=2ns+\Delta$,
$\Delta\ge0$. Work on a fixed matching cube of transversals.
Use $D_i=(I-\operatorname{flip}_i)/2$, $\mathcal L=\sum_i D_i$,
and the inverse zero on constants.

On each edge assign up to $2s$ of the changed labels as paid,
in such a way that at most one change is unpaid. Take the
assignment unchanged upon reversing the edge or complementing
both ends. Put $p_i(x)$ for the vector equal to $D_i f(x)$
on the paid components and zero elsewhere. Write
$$
       r_i=D_i f-p_i,\qquad
       u=\mathcal L^{-1}\sum_i D_i r_i .
$$
Then $u$ is odd, and at **every** corner we have
$$
   \|f(x)-u(x)\|_1\le 2ns,\qquad
      \|u(x)\|_1\ge \langle f(x),u(x)\rangle\ge \Delta .         \tag{1}
$$
The inner product is the unnormalized sum. The assignment
may vary even between parallel edges of the same square.

Indeed $p_i$ and $r_i$ are odd under complementation and under
flipping $i$. For $Q_q$ the noise operator at correlation $q$,
write $Q_q^{\ne i}$ for noise just off $i$. We have
$$
          f-u=\int_0^1\sum_i Q_q p_i\,\frac{dq}{q}
              =\int_0^1\sum_i Q_q^{\ne i}p_i\,dq .             \tag{2}
$$
The first equality uses $\mathbb E_x f=0$, $D_i p_i=p_i$ and
the Walsh multipliers of $\mathcal L^{-1}$. The second uses
oddness in $i$. The pointwise sum of the absolute values of
each paid vector is at most $2s$, so averaging and adding
proves (1). The $r_i$ themselves take values in the signed
coordinate vectors and zero.

## Selecting the unpaid change

Now take a uniform matching and uniform corner. Use the
designations and notation $b_i,D_i(x)$ from
[the local estimate](Local-Transfers.md#the-local-estimate),
writing $A_i(x)$ for its set $D_i(x)$ to distinguish it from
the operator above. Thus $A_i$ lists exactly the changes
outside designations of the moving pair, with
$|A_i|\le 1+b_i$. Write
$$
 k_c(x)=\#\{i:c\in A_i(x)\},\qquad
 H_{ic}(x)=\max(k_c(x),k_c(x^i)).
$$
Pay for every change whenever there are at most $2s$.
Otherwise leave one label $c\in A_i$ unpaid maximizing
$H_{ic}$, breaking ties by a fixed order of labels.
Such a choice exists since $|A_i|=1+b_i$ then.
All multiplicities have the required symmetry, since a
designated error is unchanged under complementation.
The designated total deficit and mean error are $O(\sqrt n)$
by [owner trimming](Concentrated-Owners.md#counting-excess-owners).

For $1\le T\le n$ let $r^{\le T}$ keep just unpaid entries
with $H_{ic}\le T$ and let $r^{>T}$ keep the rest.
Then
$$
           \mathbb E\#\{i:r_i^{\le T}(x)\ne0\}
                                  \ll n^{1/3} T^{2/3}.         \tag{3}
$$
Indeed in the local estimate take as $L_i$ all entries of
$A_i$ with $H_{ic}\le T$. On an edge counted here the entire
set $A_i$ is retained, giving a surplus of one as in (3)
of that proof.

There is also a bound after integration. Set
$$
                   u^{>T}=\mathcal L^{-1}\sum_i D_i r_i^{>T}.
$$
Then
$$
       \mathbb E\|u-u^{>T}\|_1\ll n^{5/12}T^{1/12}.             \tag{4}
$$
Thus $T=n^{1-\delta}$ with $0<\delta<1$ gives an error of
order $n^{1/2-\delta/12}$. Every remaining edge is incident
to a corner where its unpaid label occurs in more than $T$
of the sets $A_i$. The mean number of such frequent labels
at a corner is $O(n/T)$ by summing $|A_i|$.

To prove (4), first note
$$
                     \mathbb E\sum_c\sqrt{k_c(x)}\ll\sqrt n.    \tag{5}
$$
The directions with $b_i>0$ cost $O(\sqrt n)$ just by
counting all their entries. On the others every entry is
a single change. The ordinary and hidden
[exchange array bounds](Free-Squares.md#good-and-bad-edges)
apply with the following detail about deficits. In the full
exchange array at a corner keep only exchanges of two points
with $s_a=s$ and no moving error change. In every row or
column the edge between the endpoints of two kept entries
also exchanges points with $s_a=s$. Thus the uniqueness and
hidden-arrow arguments there still apply, and the matching
samples the full array uniformly. This proves (5).

Divide the unpaid entries with $H_{ic}\le T$ into dyadic bands
$r/2<H_{ic}\le r$, using $r=T,T/2,\ldots$ down to the last
$r\ge1$. For this paragraph $r$ denotes the scalar upper end
of the band. Assign each such edge to a corner attaining
the maximum. Put $B_i(x)$ equal to the signed unpaid vector
there and zero at the other end or outside the band. Let
$m_c(x)$ be the number assigned at $x$ with label $c$. Then
$$
 \begin{aligned}
   \mathbb E\sum_c\sqrt{m_c}
    &\le \left(\mathbb E\#\{c:k_c>r/2\}\right)^{1/2}
          \left(\mathbb E\sum_c m_c\right)^{1/2}\\
    &\ll (\sqrt{n/r})^{1/2}(n^{1/3}r^{2/3})^{1/2}
       = n^{5/12}r^{1/12},
 \end{aligned}
$$
by (5),(3). The unpaid vector in this band on direction $i$
equals $2D_i B_i$. Its contribution to $u$ is therefore
$2\mathcal L^{-1}\sum_i D_i B_i$. For each label $c$, the
[first moment operator bound](Free-Squares.md#a-directional-cofill-with-two-norms)
bounds the expected absolute value by $\pi\mathbb E\sqrt{m_c}$.
Add over $c$ and then sum the geometric series in the bands
to obtain (4).

## Energy of the failure to be a gradient

For the same assignment,
$$
                 \mathbb E\sum_{i,c}|D_i u_c-r_{ic}|^2
                                       \ll\sqrt n .            \tag{6}
$$
In fact the argument here works for any choice of the one
unpaid label from $A_i$ on saturated edges. Put $g_c$ equal
to the signed point approximation for each designated label,
and zero for the others. On each edge, the vector $D_i g$
differs from $p_i$ only in the following places.

* A designation owned in pair $i$ can differ if it is in
  error at an endpoint. All its changes are paid.
* At most $b_i$ additional changes can be paid, since exactly
  $2s-b_i$ moving designations change.

These costs in squared norm sum in expectation to $O(\sqrt n)$
by the mean error and (2) of the local estimate, using a
bound of four on every squared difference. The gradient of
$f-g$ thus approximates $r$ to this cost. On each fixed cube
$Du$ is the orthogonal projection of $r$ onto gradients,
by self-adjointness and idempotence of the $D_i$. This proves
(6).

In particular with $T=n^{1-\delta}$, (3) also gives
$$
       \mathbb E\sum_{i,c}|D_i u^{>T}_c-r_{ic}^{>T}|^2
                              \ll \sqrt n+n^{1-2\delta/3}       \tag{7}
$$
by the same projection bound. Meanwhile (1),(4) give
$$
     \Pr\{\langle f,u^{>T}\rangle<\Delta/2\}
                \ll n^{1/2-\delta/12}/\Delta
$$
when $\Delta>0$. These are estimates for an odd real map
generated by the high multiplicity changes. A power bound on
the excess does not yet follow. In particular the small energy
in (6) relative to $n$ controls a sum of squares, whereas the
separation in (1) is in the sum of absolute values over labels.

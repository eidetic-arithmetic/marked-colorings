# Charging the unpaid changes at one end of each edge

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Residual potential](Residual-Potentials.md) · [Local fitting](Local-Transfers.md) · [The extra neighbor](Complete-Fold.md#the-last-square)

## A pointwise square-root bound

Let $f$ be a binary palette on a middle Johnson layer with
exchange distance at most $b=2s+1$, $s$ a nonnegative integer.
Use **any fixed matching cube** with $n$ varying pairs, leaving
the other points fixed. Designate $2s$ distinct labels per
pair, the lists $C_i$ disjoint. Write
$$
 \begin{aligned}
 S_i(x)&=\{c:f_c(x)\ne f_c(x^i)\},&
 t_i(x)&=|C_i\setminus S_i(x)|,\\
 D_i(x)&=S_i(x)\setminus C_i,&
 B(x)&=\sum_{j:t_j(x)>0}|D_j(x)|.
 \end{aligned}
$$
Call a direction active if $t_i>0$, saturated if $|S_i|=b$.
On each active edge pay for all moving changes in $S_i\cap C_i$,
and use the vacant $t_i$ slots to pay for $D_i$ as far as
possible. Thus there is just one unpaid label on each active
saturated edge, and it must belong to $D_i$.

One can choose these unpaid labels and charge each at one
of the two endpoints so that, **at every corner** $x$, the
counts $m_c(x)$ charged there by label satisfy
$$
                       \boxed{\sum_c\sqrt{m_c(x)}
                                          \le 6\sqrt{B(x)}.}    \tag{1}
$$
The choice of label can respect complementation whenever the
table of edge changes is unchanged by simultaneous reversal of
all cube signs. No averaging over matchings is needed.

For example, take $s$ designations per point and write $Q$
for the mean total number of their errors against signed
point indicators. Each of the $t_i$ missing changes requires
an error at one end. Since $|D_i|\le1+t_i$, for a uniform
corner we have $\mathbb E B\le4Q$. Thus (1) gives
$$
                     \mathbb E\sum_c\sqrt{m_c}\le12\sqrt Q.     \tag{2}
$$
One may average $Q$ and the left side over random matchings.
Missing designations can be filled by distinct constant bits,
adding half their number to $Q$. For $Q=O(\sqrt n)$ this
gives $O(n^{1/4})$ for the active part of the residual
potential, as detailed below.

## The score of an incident edge

At $x$ put
$$
 \begin{aligned}
 R(x)&=\#\{j:t_j(x)>0,\ |S_j(x)|=b\},\\
 k_c(x)&=\#\{j:t_j(x)>0,\ c\in D_j(x)\},\\
 u_i(x)&=\sum_{c\in D_i(x)} k_c(x),&
 v_i(x)&=\sum_{c\in C_i} k_c(x).
 \end{aligned}
$$
We have $\sum_c k_c=B$ and $\sum_i v_i\le B$. For every
active saturated direction $i$,
$$
      R(x)\le u_i(x)+v_i(x)+u_i(x^i)+v_i(x^i).                  \tag{3}
$$

Here is the proof. For $j$ counted by $R(x)$ first test
whether there is any label of $D_i(x)$ owned in pair $j$.
If so, count $j$ against the occurrence of that label in
$D_i(x)$ itself in $u_i(x)$. This includes at most one $j$
per label. Count the case $j=i$ separately against one
self-occurrence at $x^i$, available since $|D_i(x^i)|=1+t_i>0$.

For every remaining $j$, if $S_i(x)\cap S_j(x)\ne\varnothing$,
a shared label belongs to $D_j(x)$ since $S_i(x)$ has no
label of $C_j$. Count it in $u_i(x)+v_i(x)$, at index $j$
of the corresponding multiplicity.

Otherwise $S_i(x),S_j(x)$ are disjoint sets of size $b$.
Then $S_j(x^i)$ and $S_i(x^j)$ partition their union into
two sets of size $b$. Indeed the distance from $x^i$ to
$x^j$ in the palette is $2b$, attained also by the path
through $x^{ij}$. Furthermore
$$
                         S_j(x^i)\cap S_i(x)\ne\varnothing.    \tag{4}
$$
Otherwise $S_j(x^i)=S_j(x)$ and both diagonals have distance
$2b$. The Johnson set using both points of pair $i$ and
neither point of pair $j$, with the other memberships fixed,
is adjacent to all four corners. Its list must have distance
$b$ to all four by the two diagonal equalities, impossible
since consecutive lists have odd distance $b$.

The active status of $j$ survives at $x^i$, since $S_i(x)$
has no label of $C_j$, so any missing designation of pair
$j$ is still missing. Thus a label from (4) is counted in
$D_j(x^i)$ and belongs to $S_i(x^i)=S_i(x)$. Count it in
$u_i(x^i)+v_i(x^i)$, at index $j$. Each use of a multiplicity
at either endpoint has a different index there, proving (3).

## Choosing the charges

Charge each active saturated edge at the endpoint with
larger $u_i+v_i$, breaking ties arbitrarily. By (3), for
every edge charged at $x$ we have
$$
                          u_i(x)+v_i(x)\ge R(x)/2 .
$$
From now on work separately at each corner, suppressing
$x$. There is nothing to prove for $R=0$.

For the charged edges with $v_i\ge R/4$, use any label of
$D_i$. Their number is at most $\min(R,4B/R)\le2\sqrt B$,
which also bounds their contribution to (1). All remaining
charged edges satisfy $u_i\ge R/4$.

While $r>0$ such edges remain unassigned, let $d_c$ be the
number of these containing label $c$ in their $D_i$.
Since
$$
          \sum_c k_c d_c=\sum_{i\ {\rm remaining}}u_i
                            \ge rR/4,\qquad \sum_c k_c=B,
$$
there is a label occurring on $d\ge rR/(4B)$ of the edges.
Assign it on all $d$ and continue with $r-d$ edges. Its
contribution costs at most
$$
           \sqrt d\le 2\sqrt{B/R}\,\frac d{\sqrt r}
                    \le 2\sqrt{B/R}\int_{r-d}^r t^{-1/2}\,dt .
$$
The integrals telescope, starting with at most $R$ edges,
so the cost is at most $4\sqrt B$. Together these give (1)
by subadditivity of the square root.

If the change lists are invariant at opposite corners and
$n\ge2$, no edge is its own opposite. Choose tied endpoints
in opposite pairs and use identical choices in the greedy
steps at opposite corners. When $n=1$ there is only one edge
and its unpaid label already has the required symmetry.

## Integrated derivative

View $f$ as signs, put $\partial_i=(I-\operatorname{flip}_i)/2$,
$\mathcal L=\sum_i\partial_i$, and let $r_i$ equal $\partial_i f$
on the unpaid label of each active saturated edge, zero
elsewhere. With the inverse zero on constants,
$$
        \mathbb E\left\|\mathcal L^{-1}
                        \sum_i\partial_i r_i\right\|_1
             \le 6\pi\,\mathbb E\sqrt B\le12\pi\sqrt Q .        \tag{5}
$$
Indeed keeping each unpaid derivative only at the endpoint
charged gives an array $A_i$ with $r_i=2\partial_i A_i$.
The [first moment bound](Free-Squares.md#a-directional-cofill-with-two-norms)
on each label costs $\pi\mathbb E\sqrt{m_c}$, proving (5).
This is exactly the active contribution in the
[pointwise separation argument](Residual-Potentials.md#pointwise-separation-without-consistent-assignments)
when $f$ is opposite at complements. The inactive saturated
edges still have one prescribed unpaid change each.

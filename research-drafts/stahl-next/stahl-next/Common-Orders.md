# Two simultaneous parity prescriptions from one start

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem

Let $V$ be symmetric over $\mathbb F_2$ with zero diagonal,
regarded as a graph. For an ordering $\pi$ of its vertices put
$$
                  L_i(\pi)=\sum_{j\text{ before }i}V_{ij}.
$$
Call a component even when all its degrees are even, including
a singleton. Give two arbitrary vectors $s,t$ on the vertices.

**There are orders $\pi,\tau$ and one common vector $x$ with**
$$
                   Vx+L(\pi)=s,\qquad Vx+L(\tau)=t              \tag{1}
$$
if and only if on each component $C$,
$$
       \sum_{i\in C}s_i=\sum_{i\in C}t_i,
  \qquad\text{with common value }|E(C)|\pmod 2
               \text{ when } C\text{ is even}.                 \tag{2}
$$

Thus two independently feasible prescriptions in the
[quadratic order lemma](Quadratic-Paths.md#which-change-vectors-can-a-quadratic-cube-realize)
with matching component sums are feasible with a common start,
using possibly different orders. The two quadratic functions may have different linear
and constant terms as long as their polar matrix is the same,
since their linear terms can be absorbed in the targets.

## Increasing rank on an isotropic subspace

For each order $\pi$ let $W_\pi$ have columns
$$
                 w_i=\sum_{j\text{ before }i} V_{ij}(e_i+e_j).
$$
Thus $W_\pi+W_\pi^\top=V$. On processing vertices in order
$\pi$ and inserting each at the beginning or end, placing $i$
first reverses its comparison with every earlier vertex. These
decisions are independent, so the resulting $L$ vectors fill
$L(\pi)+\operatorname{im}W_\pi$.

Let $K$ be the space of vectors constant on each component.
For any subspace $U$ totally isotropic for $V$, meaning
$p^\top V q=0$ for all $p,q\in U$, there is an order with
$$
                      U\cap\ker W_\pi^\top=U\cap K.              \tag{3}
$$
Indeed maximize the rank of $W_\pi^\top$ on $U$. If some
$p$ in the left side is nonconstant on a component, take an
edge $ij$ joining different values and of minimum separation
in the order, with $i$ first. We may make $i,j$ consecutive
without changing any edge direction. With edges directed
forward no longer directed path from $i$ to $j$ exists, since
it would include a shorter edge joining different values.
List all strict predecessors of $j$ other than $i$ first,
then $i,j$, then the rest, preserving relative orders within
the two lists.

Now interchange $i,j$. This adds $uu^\top$ to $W_\pi$,
where $u=e_i+e_j$. But $u$ is outside $W_\pi^\top U$.
In fact $p^\top u=1$ while for every $q\in U$,
$$
              p^\top W_\pi^\top q
                 =p^\top(V+W_\pi)q=0.
$$
The new image contains $u$, the new value at $p$, and hence
contains the old image as well. This contradicts maximality.
The other inclusion in (3) is immediate.

## Two successive choices of order

First apply (3) to $\ker V$ to choose $\pi$. Put
$P=\ker W_\pi^\top$. This space is totally isotropic for
$V=W_\pi+W_\pi^\top$. Thus $U=P+\ker V$ is also totally
isotropic. Apply (3) to $U$ to choose $\tau$.

Allowing the two lists of insertion decisions and the common
start to vary independently, we obtain the translation of the
column space
$$
 \operatorname{im}
 \begin{pmatrix}
 V&W_\pi&0\\
 V&0&W_\tau
 \end{pmatrix}
$$
by $(L(\pi),L(\tau))$. A vector $(p,q)$ annihilates the columns
precisely if $p\in P$, $q\in\ker W_\tau^\top$ and $p+q\in\ker V$.
In particular $q\in U$, so $q\in K$ by the second choice. Since
$K\subseteq P$, now $p+q\in P\cap\ker V\subseteq K$ by the
first choice. Hence $p,q\in K$ and $p+q$ is supported just on
even components. These are exactly all annihilators of the columns.

Each $L$ sums to $|E(C)|$ in $C$ because each edge contributes
once. The translated conditions are therefore (2), proving
sufficiency. Their necessity follows also by summing (1).
Each of the two order searches takes at most the number of
vertices in rank increases, with each increase and the final
linear solve obtainable by Gaussian elimination.

Matching component sums alone cannot suffice for an arbitrary
number of prescriptions. For a triangle take the four odd targets.
Every order contributes a unit vector at its middle vertex,
so a common start can realize at most three of the four.

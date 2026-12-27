# Compressing a union of interaction components

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A dimension reduction

Use the [cube equations](Matching-Squares.md#an-exact-projection)
on $Q_n$. Two axes interact when $a_{ij}$ is nonzero somewhere.
Write $b_n$ for the minimum total number of marked edges.

**If for each interaction component of size $d$ the sharp lower
bound $2^d$ holds in dimension $d+1$ with one specified isolated
axis, then the given cube has at least $2^{n-1}$ marks.**
The other $d$ axes in the required lower bound interact only
in pairs already interacting in the component.

Thus arbitrary unions of components of size at most four give
the sharp bound by [sharpness through dimension five](Matching-Squares.md#sharp-through-dimension-five).
A counterexample in the smallest dimension of failure must
have connected interaction graph or a component of size
$n-1$ and one isolated axis. In the latter case the compression
would still have dimension $n$.

## The ordinary square sums

Write $B$ for antipodal reversal, $D_i$ for binary difference
and $g_i=Bf_i$. Put $C_{ij}=D_j g_i+D_i g_j$.
An equivalent test keeps the mandatory marks at
$r_i=g_i+Bg_i+\delta_i=1$ and requires **each square with
$C_{ij}=1$ to have marks in both directions on that same
square**. Indeed $a_{ij}+D_jr_i=C_{ij}$. If both $i$-edges
are unmarked then $D_jr_i=0$ there, so testing $a_{ij}$ or
$C_{ij}$ gives exactly the same condition. Test both directions,
using $a_{ji}=B a_{ij}$. Adding an arbitrary gradient to $g$
therefore changes only the mandatory marks in this formulation.

## Two opposite restrictions

Take any nonempty union $A$ of interaction components,
$d=|A|$. Write inputs as $x$ on $A$, $y$ on its complement,
using bars for reversal on either part. For $i,j\in A$ and
$k\notin A$ the vanishing cross terms give
$$
 D_k(D_j f_i+D_i f_j)=D_jD_i Bf_k+D_iD_j Bf_k=0 .
$$
Thus at fixed $y$ the two lists $p_i(x)=f_i(x,y)$ and
$q_i(x)=f_i(x,\bar y)$ have the same ordinary square sums.
Consequently $p_i+q_i=D_i h$ for a function $h$ on $Q_d$,
by path integration using adjacent exchanges and backtracking.

Use these two lists and their original constants on the
horizontal layers of a $(d+1)$-cube. On the added axis $c$ use
$$
            f_c(x)=h(\bar x),\qquad
            \delta_c=1+\sum_{i\in A}\delta_i .
$$
Then $a_{ic}=D_i h+D_i h=0$. The horizontal $r_i,a_{ij}$
are precisely the original tests on the two layers since
the new reversal exchanges these layers and reverses $x$.
Keep the horizontal marks unchanged and mark a $c$-edge
at each zero of
$$
            \chi_A(x,y)=\sum_{i\in A}\delta_i+h(x)+h(\bar x),
$$
since $r_c=1+\chi_A$. If $m_A(y)$ counts the original marks
in the $A$ directions on layer $y$, this proves
$$
   m_A(y)+m_A(\bar y)+|\{x:\chi_A(x,y)=0\}|\ge b_{d+1}.       \tag{1}
$$
One can use on the right the minimum restricted to the
indicated interaction graph, allowing deletions of edges.

## Adding the local parities

For any order of $A$,
$$
      \chi_A(x,y)=\sum_{i\in A}r_i(x,y)
       +\sum_{i\prec j\ \text{in }A}a_{ji}(x^{(i,j)},y),
$$
where $x^{(i,j)}$ flips the bits strictly between $i,j$.
Indeed repeat the [row telescoping](Matching-Squares.md#an-odd-sum-for-every-corner-and-order)
within $A$. The extra terms beyond the $\delta_i$ are
$\sum_i (p_i+q_i)(x^{<i})$, since the two inner endpoints
differ in bit $i$ and the outside layer. This sum integrates
the gradient of $h$ from $x$ to $\bar x$.

Order all components consecutively. The full row identity and
zero cross terms give $\sum_A\chi_A=1$ modulo two pointwise
for the component partition. If the required sharp bounds hold,
averaging (1) gives $\sum_{i\in A}\mu_i\ge\Pr(\chi_A=1)$,
where $\mu_i$ is the fraction of marked $i$-edges. Summing
proves the theorem.

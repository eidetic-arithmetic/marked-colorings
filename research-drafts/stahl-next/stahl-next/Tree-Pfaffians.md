# Simultaneous changes with disjoint assignments

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Common zeros on time simplices](Tree-Frequencies.md#a-common-zero-on-the-time-simplices) ·
[Tree path weights](Tree-Path-Counts.md#the-signed-weight-of-a-tree)

## The allocation theorem

Put $n=2m\ge4$, $k=m-1$ and $l=2k+1$. On the $m$-sets
of $n$ points take any finite list of antipodal signings $h_j$.
Prescribe nonnegative integers $r_j$ of sum $k$.

There is one Johnson path to a complement whose exchanges form
a spanning tree, with this property. **Delete any one exchange
from the list of steps. The other steps can be assigned to the
signings so that each $h_j$ receives exactly $2r_j$ steps, all
changing that sign.** The assignment may depend on which step
was deleted.

In particular for every nonempty set $I$ of labels,
$$
 \#\{\text{steps changing at least one }h_j,\ j\in I\}
                    \ \ge\ 1+2\sum_{j\in I}r_j.                   \tag{1}
$$
Indeed at least one step changes some such sign by antipodality.
Delete one of these steps. Conversely (1) implies the assignment
property by Hall's theorem after making $2r_j$ copies of each
label. For the full set of labels (1) says **every** step is a
change for at least one label. For a singleton it recovers the
[frequency bound](Tree-Frequencies.md#the-theorem).

More precisely the number of ordered tree paths satisfying the
assignment property is at least
$$
                       2l!\,2^k\,\frac{k!}{(2k)!}
                                \prod_j\frac{(2r_j)!}{2^{r_j} r_j!}.
                                                                    \tag{2}
$$
For a single label this is the [sharp count](Tree-Path-Counts.md#the-sharp-bound).

## A Pfaffian identity for labeled vertices

Take any map $v$ from the middle sets to real unit vectors with
$v(\bar X)=-v(X)$. On a path with visits $X_i$ put
$$
          v_i=v(X_i),\qquad v_{i+l}=-v_i,\qquad
          g_i=v_i-v_{i-1}.
$$
Thus the $l$ transitions are indexed by $0,\ldots,l-1$,
with zero representing the closing step after complementation.
Form the skew matrix given above its diagonal by
$$
                    Q_{ij}=\langle g_i,g_j\rangle\qquad(i<j).
$$
Every row sum is zero. In fact the row sum at $i$ is the
inner product of $g_i$ with
$\sum_{j>i}g_j-\sum_{j<i}g_j=-v_i-v_{i-1}$.

Write $Q^{\hat a}$ for the principal matrix deleting index $a$.
Using the [normalized signed measure](Tree-Retractions.md#a-uniform-projection-to-geodesics)
on tree paths, we have
$$
     \mathbb E_\mu\!\left[(-1)^a\operatorname{Pf}Q^{\hat a}\right]
                              =(-1)^k .                           \tag{3}
$$
The expression inside the expectation is independent of $a$
on each individual path. This follows from the zero row sums,
by changing the omitted coordinate on the quotient by the
all-ones vector. Equivalently the top power of the alternating
form is proportional to contraction of coordinate volume with
that vector.

To prove (3), use the time variables and the
[connection calculation](Tree-Frequencies.md#a-common-zero-on-the-time-simplices)
on the same simplices. Write $u_i=t_{i+1}-t_i$ and replace the
canonical connection by
$$
   \alpha=\sum_i u_i\,dt_i+
       \tfrac12\sum_{i<j}\langle v_i,v_j\rangle
                             (u_i\,du_j-u_j\,du_i).
$$
The correction is invariant under twisted rotation. Indeed for
the pairs whose order changes, one vector changes sign as well.
It vanishes in the translation direction and restricts to the
same rule on faces since a deleted $u_i$ and its tangential
differential vanish. Thus the integral of $(d\alpha)^k$ over
the weighted simplices is unchanged.

On the section $t_0=0$, the coefficient at
$dt_i\wedge dt_j$ for $1\le i<j\le l-1$ in $d\alpha$ is exactly
$Q_{ij}$. For nonconsecutive slots this is the mixed difference
of the inner products from the correction. For $j=i+1$ that
difference needs the term $-\langle v_i,v_i\rangle=-1$, supplied
by the canonical connection. The integral on a simplex therefore
equals $k!\operatorname{Pf}(Q^{\hat 0})/(2k)!$. For the canonical
connection alone the corresponding Pfaffian is $(-1)^k$,
as only the consecutive matching contributes. This proves (3).

## Extracting simultaneous assignments

Give sign $h_j$ a variable $z_j\ge0$ and take
$v(X)=(\sqrt{z_j}h_j(X))_j$. Removing the unit normalization by
homogeneity, (3) becomes the polynomial identity
$$
       \mathbb E_\mu\!\left[(-1)^{a+k}
           \operatorname{Pf}\left(\sum_j z_j Q(h_j)^{\hat a}\right)
                      \right]=\left(\sum_j z_j\right)^k.           \tag{4}
$$
Here $Q(h_j)$ is the matrix for the scalar sign. In particular
the coefficient of $\prod_j z_j^{r_j}$ is nonzero on at least
one tree path, and the signed coefficient is the same for
every deletion on that path.

To expand this coefficient, partition the $2k$ remaining indices
into labeled parts of sizes $2r_j$. Each partition contributes
up to a shuffle sign the product of the Pfaffians for the
individual parts. This follows by grouping the perfect matchings
in the Pfaffian expansion by which indices their labels cover.
On a part assigned to $h_j$ the entries above the diagonal are
$g_i g_{i'}$, with $g_i$ the scalar changes of that sign. Hence
the Pfaffian is the product of these changes, since the even
skew matrix of ones above the diagonal has Pfaffian one by
expansion along its first row. Thus any nonzero contribution
gives the required assignment, proving the theorem.

Each path coefficient has absolute value at most
$4^k(2k)!/\prod_j(2r_j)!$. Each path has absolute signed mass
at most $1/(2l!4^k)$ by the
[star weight bound](Tree-Path-Counts.md#the-two-largest-possible-weights)
and the [winding normalization](Exchange-Forests.md#a-winding-identity).
Comparing to $k!/\prod_j r_j!$ on the right of (4) proves (2).

## Forcing every remaining change away from chosen points

Fix a set $D$ of points and nonnegative integers $s_p$ for
$p\in D$ of sum $a\le m-1$. Use the signs of membership of
these points with quotas $s_p$, and one arbitrary antipodal
sign $h$ with quota $m-1-a$. There is a tree path with
$$
  d_p\ge 2s_p+1\quad(p\in D),\qquad
  \#\{\text{changes of }h\}\ge 2m-1-2a,
$$
on which every exchange missing $D$ changes $h$.

More generally, for any subset $B\subseteq D$ at most
$2\sum_{p\in B}s_p$ steps can both preserve $h$ and miss
$D\setminus B$. Apply (1) to $h$ and the membership signs
outside $B$. The condition at $B=\varnothing$ is the first
assertion about exchanges missing $D$.

# A weight-independent bound on the first three units

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Uniform owner errors](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Error transversals](Error-Transversals.md#the-first-three-units-are-sublinear-for-bounded-weights) ·
[Entropy of an erroneous name](Residual-Entropy.md#entropy-of-the-erroneous-name)

## Result

Let $f$ be a list of $2sn+3$ signs on the $n$-cube, with
$s$ a nonnegative integer, opposite at antipodes. Suppose
its Hamming distance on each edge is at most $2s+1$. Let
$r$ be the least distance of excess at least three, where
$$
                 E(x,y)=d_H(f(x),f(y))-2s\,d_H(x,y).
$$
Then
$$
                 \boxed{r\ll n^{4/5}\log^{1/5}(2n).}           \tag{1}
$$
The constant is absolute. The result also holds on
$J(2n,n)$, using exchanges for the input distance, by
restriction to any matching cube. In particular this
holds in **every** [actual marked extension](Opposite-Slices.md#two-distances)
at arbitrary weights after equalization.

The argument uses a noisy comparison before applying
entropy to cube edges. With high probability the sets of
errors at a noisy pair differ in at most two names.
Their intersection must have high probability as a set
obtained by deleting at most two errors. This leaves
exactly one rare name on each side. Changing the rare
name on an edge costs two changes unless a moving
coordinate pays for it.

## Classes of small diameter

Write $P=n/r$ and use natural logarithms. As in the
[assignment for error transversals](Error-Transversals.md#the-first-three-units-are-sublinear-for-bounded-weights),
splitting paths into lengths below $r$ and using
$E(x,-y)=3-E(x,y)$ gives $|E(x,y)|=O(P)$ everywhere.
Apply [uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem)
with weights $2s$. Reverse signs as needed and retain
at most $2s$ assigned names per coordinate, moving the
excess to a separate list with full reading $H(x)$.
Let $T(x)$ be the set of errors among the retained names,
each predicted by its owner's bit. For an integer $K=O(P)$,
$K\ge P$, we have all of the following.

* The separate list has length at most $K$.
* At most $K$ coordinates are short, meaning they retain
  fewer than $2s$ names.
* At every vertex $|T(x)|\le K$.

If $T(x)=T(y)$ and $H(x)=H(y)$, then $E(x,y)\le0$.
So $d_H(x,-y)\ge r$ by complementation. Each class $A$
of the pair $(T,H)$ has measure at most
$\exp(-r^2/(2n))$ under uniform probability. Indeed
$d_H(x,A)-d_H(x,-A)$ has mean zero, changes by at most
two per bit, and is at most $-r$ on $A$. Apply the
bounded differences inequality.

Put
$$
                          h=\frac{r^2}{4n}.
$$
We may assume $h\ge C_0(K+\log(2n))$ for a sufficiently
large absolute constant $C_0$. Otherwise $h^2\ll
nK\log(2n)$ already, using $h\le n$ and $K\ge1$, which
implies (1). Consequently for every fixed set $U$,
$$
                         \Pr(T=U)\le e^{-h}                   \tag{2}
$$
by summing over $H$.

## A shared set with at most two deletions

Take uniform $X$ and independently flip each bit with
probability $p$ to give $Y$, where
$$
                   100\log(2n)/h\le p\le1/2 .
$$
For any event $A$ of cube measure $a$, the
Bonami–Beckner inequality gives
$$
                  \Pr(X,Y\in A)\le a^{1/(1-p)}.               \tag{3}
$$
Indeed the left side is the squared $L^2$ norm of
the indicator after noise with correlation
$\sqrt{1-2p}$, bounded by the squared $L^{2-2p}$ norm
before noise.

For a name $a$ and a set $S$ put
$$
  u_a=\Pr(a\in T(X)),\qquad
  v_S=\Pr(S\subseteq T(X),\ |T(X)\setminus S|\le2).
$$
Call a name rare when $u_a\le e^{-h/4}$ and a set frequent
when $v_S>e^{-h/4}$. We claim that except with probability
$O(n^{-10})$,
$$
  |T(X)\triangle T(Y)|\le2\quad\Longrightarrow\quad
  \begin{array}{l}
   \text{each endpoint has exactly one rare error,}\\
   \text{and these two names are different.}
  \end{array}                                                 \tag{4}
$$

We have
$$
                   \sum_a u_a\le K,\qquad
                   \sum_S v_S\le (K+1)^2.
$$
The second bound counts all ways of deleting at most
two names at a given vertex. By (3), the probability of
a rare name appearing on both sides is at most
$K e^{-ph/4}$. Likewise the chance that the same set
which is not frequent can be obtained on both sides
by deleting at most two names on each side is at most
$(K+1)^2 e^{-ph/4}$. These errors are $O(n^{-10})$ since
$K=O(n)$.

Now take $S=T(X)\cap T(Y)$. When the premise in (4)
holds, except for the above events $S$ is frequent
and contains no rare name. Moreover a uniform vertex
has exponentially small chance of having $T$ equal to
**any** frequent set or to such a set plus one nonrare
name. By (2) this chance is at most
$$
       (K+1)^2 e^{h/4}(1+K e^{h/4})e^{-h}=O(n^{-10})
$$
for large enough $C_0$. Apply this at both ends. Each
end must add a name to $S$. By the premise in (4) each
adds exactly one, and it must be rare. This proves (4).

## Entropy of the unique rare name

Take $p=100\log(2n)/h$. With probability at least $1-O(Kp)$
the premise in (4) holds. The chance of moving any short
coordinate or any owner in either set of errors is at most
$3Kp$, using reversibility at the second endpoint. The
chance of at least $r$ flips is at most $Pp$ by Markov's
inequality. Off these events the retained names pay the
entire baseline, plus the differences in the two error
sets. Since the excess is at most two this proves the
assertion. By (4) we conclude
$$
      \Pr(\text{$T(X)$ contains exactly one rare name})
                                      =1-O(Kp).                \tag{5}
$$

Record $Z(x)$ equal to that unique rare name wherever
it exists, and a common blank symbol otherwise. If the
blank has probability at least $1/2$, (5) gives
$h\ll K\log(2n)$, implying $h^2\ll nK\log(2n)$.
Otherwise the Shannon entropy of $Z$ is at least $h/8$,
since each nonblank class has measure at most $e^{-h/4}$.

By the cube edge-isoperimetric inequality, the entropy
in bits is at most the mean number of incident edges
changing $Z$. This follows by summing the lower bound
$|A|\log_2(2^n/|A|)$ on the edge boundary of each class
$A$ and dividing by $2^n$. Edges touching blanks cost
$O(nKp)$ in this mean. Among the other edges, changing
$Z$ changes at least two error bits. If the moving
coordinate is full and owns no error at either end,
this would give excess at least two on an edge.
Thus these edges cost at most $3K$ in the mean, counting
short coordinates and owners of errors at both endpoints.

Combining the bounds,
$$
                h\ll K+nKp,\qquad
                h^2\ll nK\log(2n).
$$
Substitute $h=r^2/(4n)$ and $K\ll n/r$ to get
$r^5\ll n^4\log(2n)$, proving (1).

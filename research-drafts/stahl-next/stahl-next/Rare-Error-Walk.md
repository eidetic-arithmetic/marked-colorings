# Four observations of a walk remove the logarithmic loss

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[Uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem) ·
[Small classes](Rare-Error-Entropy.md#classes-of-small-diameter) ·
[Undoing moves](Undoing-Moves.md#the-bound)

## Result

Let $s$ be any nonnegative integer, and let $f$ consist
of $2sn+3$ binary labels on the $n$-cube. Require opposite
readings at antipodes and Hamming distance at most $2s+1$
on edges. Write
$$
                   E(x,y)=d_H(f(x),f(y))-2s\,d_H(x,y)
$$
and let $r$ be the first distance with $E\ge3$. Then
$$
                              \boxed{r\ll n^{2/3}} .             \tag{1}
$$
The constant is absolute. By using any matching cube
this also holds on $J(2n,n)$ with input distance in
exchanges, and hence in every
[actual marked extension](Opposite-Slices.md#two-distances)
at arbitrary weights.

We follow a stationary walk. At four deterministic
observation times we expect a unique rare error, different
at each time. The first loss of uniqueness is a stopping
time. The errors then present rarely own any direction
of a future step. Conversely, at each observation time
the errors present rarely own any direction of a past
step. These two facts permit a direct comparison between
the stopping point and **all** subsequent observations.

## The cost of a set of errors

Use the [small diameter argument](Rare-Error-Entropy.md#classes-of-small-diameter).
We have $K\ge n/r$ with $K=O(n/r)$, disjoint lists of
at most $2s$ labels per coordinate and at most $K$ labels
outside the lists. The total shortage below $2s$ is at
most $K$ as well, since there are $2sn+3$ labels.
Predict each listed label by the corresponding coordinate,
after individual sign reversals. Let $T(x)$ be the set of
wrong predictions at $x$. We have $|T(x)|\le K$ everywhere.

Put $h=r^2/(4n)$. Suppose for contradiction that $h/K$
tends to infinity along a sequence. This suffices since
$h/K\asymp r^3/n^2$. We also have $h/\log(2n)\to\infty$
since $hK^2\ge n/4$. The small diameter bound gives
$$
                       \Pr(T(X)=U)\le e^{-h}                   \tag{2}
$$
for every fixed set $U$ of names and uniform $X$.

For a name $a$ in some error set let $q_a=\Pr(a\in T(X))$
and $L_a=\log(1/q_a)$, using natural logarithms. Call
$L(U)=\sum_{a\in U} L_a$ the score of any set of these
names. The number of sets with score at most $h/2$ is
at most $e^{h/2+K}$ since
$$
                \sum_U e^{-L(U)}=\prod_a(1+q_a)\le e^K.
$$
Thus by (2)
$$
                   \Pr(L(T(X))\le h/2)\le e^{-h/2+K}.          \tag{3}
$$

## One rare error at a uniform observation

Take $Y$ by moving each coordinate of $X$ independently
with probability $0<p\le1/2$. By
[the noise inequality for an event](Rare-Error-Entropy.md#a-shared-set-with-at-most-two-deletions)
we have
$$
          \Pr(a\in T(X)\cap T(Y))\le q_a^{1/(1-p)}
                                            \le q_a e^{-pL_a}.
$$
On the other hand, the error difference costs its full
size in excess, except that each differing name on a
moving axis contributes minus one instead of one, and
each unit of shortage on a moving axis costs one. Thus
$$
 2\sum_a q_a(1-e^{-pL_a})
     \le \mathbb E |T(X)\triangle T(Y)|
     \le 2+9Kp.                                                \tag{4}
$$
Indeed splitting into distances below $r$ gives
$E(X,Y)\le 2+4d_H(X,Y)/r$, of expectation at most
$2+4Kp$. At each endpoint the expected number of errors
on moving axes is at most $Kp$ by reversibility, and
the expected moving shortage is at most $Kp$.

Call a name rare if $L_a\ge H$, with $H=\sqrt{Kh}$,
so $K\ll H\ll h$ with both ratios tending to zero.
At $p=1/H$, (4) and $1-e^{-u}\ge u/2$ for $0\le u\le1$
give
$$
            \mathbb E\sum_{a\in T(X),\ L_a<H} L_a
                                  \le 2H+9K=o(h).             \tag{5}
$$
Consequently $T(X)$ contains a rare name with probability
$1-o(1)$ by (3). At $p=1/\sqrt{KH}$ we have $Kp=o(1)$
and $pH\to\infty$, so (4) gives
$$
                             \sum_{a:L_a\ge H}q_a\le1+o(1).
$$
Thus a uniform observation has **exactly one** rare error
with probability $1-o(1)$. Moreover whenever $pH\to\infty$,
two observations at noise rate $p$ share a rare name
with probability at most $(1+o(1))e^{-pH}=o(1)$.

## The stopping point and the later observations

Start uniformly. Run independent rate-one Poisson clocks
on the $n$ coordinates, flipping a bit at every ringing.
Observe at times $0,t,2t,3t$ with $t=1/\sqrt{KH}$.
The observations are each uniform. At separation $jt$,
$j=1,2,3$, their noise rate is $(1-e^{-2jt})/2\sim jt$.
It follows from the preceding estimates that with
probability $1-o(1)$ each observation has a unique rare
error, the four rare names are distinct, and every
observation has nonrare score at most $h/4$.

Stop the first time in $[0,t]$ that the number of rare
errors differs from one, using time $t$ if it never does.
Write $Z$ for the stopping vertex, and continue the walk
to $3t$. The following also hold simultaneously with
probability $1-o(1)$.

1. There are fewer than $r$ steps in total and no short
   direction is used. On every step neither endpoint has
   an error owned by the direction of that step.
2. At each observation none of the owners of its errors
   has moved earlier in the walk. No owner of an error at
   $Z$ moves after stopping.
3. Every visited vertex has full error score above $h/2$.

Indeed the expected step count is $3nt=o(r)$ and
the expected count of short steps is at most $3Kt=o(1)$.
For the last assertion of item 1 use the independence of
the next direction and current state, and reverse for the
other endpoint. This costs at most $6Kt$ in expectation.
The walk up to each fixed observation is reversible,
so the cost of checking earlier steps for that observation
is at most $3Kt$. At the stopping time the future clocks
start afresh, giving the same bound for the future check.
For item 3 the expected number of violations is bounded
by $(1+3nt)e^{-h/2+K}=o(1)$ by (3), since conditional on
all clock rings each visited vertex is uniform.

Fix a walk with all these properties. By item 1, the
moving list spends $2s$ changes at each step. Hence the
error set can change by at most one name in the step.
The first two observations have different rare errors,
so the number of rare errors must depart from one by
time $t$. In particular $T(Z)$ has zero or two rare
names.

For **each** of the three later observations $Y$, at
$t,2t,3t$, the distance from $Z$ is below $r$, all
moving lists are full and all errors of both readings
are stationary by items 1 and 2. Therefore
$$
                          |T(Z)\triangle T(Y)|\le2.
$$
If $T(Z)$ had no rare name, its full score would be
at most $h/4+2H<h/2$, contrary to item 3. It has two
rare names, so the unique rare name of each $Y$ must
be among these two. This is impossible for three distinct
names. The contradiction proves (1).

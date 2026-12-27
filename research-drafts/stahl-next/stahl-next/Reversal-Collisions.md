# A square-root bound in the number of weighted pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Fix a perfect matching on $2k+2$ points, $k\ge2$. Keep the $k$-sets
taking at most one point per pair and use disjointness for adjacency.
Give the points nonnegative integer weights of sum $W$ supported
on $t$ pairs. For an absolute $C$ and positive integer $d$ with
$$
                         2d+1>C\sqrt t ,
$$
the price of $d+e(S)$ is at least $W+2d+2$. For $d\le k$ this
is exact on the full ground by the usual upper bound and added
stars. In particular on the full ground one can use any $2t$
weighted points by choosing the matching accordingly.

This makes the [square-root bound](Square-Root-Threshold.md#theorem)
independent of the number of unweighted pairs. We replace the
[interpolation estimate](Hadamard-Collisions.md#controlling-a-vector-from-a-short-list)
by a comparison of two paths ordered in opposite ways on a block
of coordinates. The new estimate only bounds the number of
coordinates of **intermediate** size in a vector of means. That
suffices for a different continuous test in the collision argument.

## Paid paths and reversals

Suppose $W+2d+1$ names suffice. The case $t=0$ follows from
[the initial range](sparse-directions.md#the-initial-range),
so take $t\ge1$. As in the
[complementary palettes](sparse-directions.md#palettes),
equalize the weights in each pair to $s_i$ and take
$$
       N=2\sum_i s_i+2d+1,\qquad L_i=2s_i+1,\qquad b=t-2d-1.
$$
Write $F_\alpha(z)\in\{\pm1\}^N$ for the membership signs,
where $\alpha$ is a choice on the $t$ designated paid pairs
and $z$ is a choice on all remaining free pairs. In particular
$F_{-\alpha}(-z)=-F_\alpha(z)$.

Temporarily fix $z$. Let $f_c(\alpha)$ be the $c$-th entry of
$F_\alpha(z)$, let $D$ denote Hamming distance and put
$$
 \delta_\alpha=D(F_\alpha(z),F_\alpha(-z))
      =N-D(F_\alpha(z),F_{-\alpha}(z)),\qquad
                    B_\alpha=b+\delta_\alpha.
$$
Order the paid cube from $\alpha$ to $-\alpha$, coordinate by
coordinate, putting the value at $\alpha$ first in each bit.
A full monotone path has total Hamming length at most
$\sum_{i\text{ paid}} L_i=N+b$. Each sign changing between
its ends consumes at least one unit. Hence on each full path at
most $B_\alpha/2$ signs can change at least twice. Indeed if
a sign differs at the ends its number of changes is odd, and
two or more changes cost at least two beyond the minimum in
either case.

## Comparing two orders

Fix paid starts $\alpha,\beta$ and let
$J=\{i:\alpha_i\ne\beta_i\}$. Separate the signs into two classes
according as $f_c(\alpha)$ and $f_c(\beta)$ agree or differ.
Associate to them blocks
$$
   J_c=
   \begin{cases}
      J & f_c(\alpha)=f_c(\beta),\\
      [t]\setminus J & f_c(\alpha)\ne f_c(\beta).
   \end{cases}
$$
We claim
$$
           \sum_c\sum_{S:S\cap J_c\ne\varnothing}
                       \widehat f_c(S)^2
                     \le 4(B_\alpha+B_\beta).                   \tag{1}
$$
Here all Walsh coefficients use the uniform paid cube.

Treat one class at a time with its common block $I$. Take any
two paid vertices $u,v$ agreeing outside $I$, and let $a,w$
be their meet and join in the $\alpha$ order. Choose two full
monotone paths from $\alpha$, through $a,u,w$ and $a,v,w$,
respectively, omitting repetitions. Also take two full monotone
paths from $\beta$ through the corresponding triples, reversing
each triple if $I=J$. This works since the two orders on this
subcube are opposite for the first class, identical for the second.

If $f_c(u)\ne f_c(v)$ in this class, at least one of the four
paths has two or more changes of $f_c$. Otherwise, already from
the two paths starting at $\alpha$, the values at $a,w$ must
differ. In that case the value at $a$ must be $f_c(\alpha)$.
For the first class the reversed triples from $\beta$ require
the same value at $w$. For the second class the triples from
$\beta$ require the opposite value at $a$. Both are impossible.

Thus at most $B_\alpha+B_\beta$ signs in the class differ on any
such $u,v$. Draw $u$ uniformly and resample the bits in $I$
independently to get $v$. The probability of disagreement for
each sign is half its squared Walsh mass on the sets meeting $I$.
This gives a bound $2(B_\alpha+B_\beta)$ on the squared mass
for each class. The paths can be different for the two classes.
Adding the bounds gives (1).

## Only a few intermediate means

Take a list $\mathcal A$ of $l$ paid starts with $t\le l\le2t$,
using $t$ orthonormal columns of signs under the uniform law
on the list. Use, for instance, $t$ distinct Walsh characters on
a binary group of order the least power of two at least $t$.
Put $\bar B=\mathbb E_{\alpha\in\mathcal A}B_\alpha$.

For fixed $\alpha,c$, choose an index $i_c$ minimizing the
probability over $\beta\in\mathcal A$ that $i_c\in J_c$.
Any two distinct indices have probability $1/2$ of lying on
different sides of $J_c$, regardless of the class chosen for
this sign. Indeed the products $\alpha_i\beta_i$ and
$\alpha_j\beta_j$ are orthogonal as functions on the list.
Consequently every index apart from $i_c$ belongs to $J_c$
with probability at least $1/4$. Averaging (1) over $\beta$
and then over $\alpha$ shows
$$
  \mathbb E_\alpha\sum_c
      \left(1-\widehat f_c(\varnothing)^2-
                      \widehat f_c(\{i_c\})^2\right)
                       \le 32\bar B.
$$
This includes $t=1$ with zero left side.
For any sign of mean $u$ every singleton coefficient has
magnitude at most $1-|u|$, by its two conditional means.
Thus for the vector $a(z)=\mathbb E_\gamma F_\gamma(z)$,
where $\gamma$ is uniform on the entire paid cube,
$$
           \sum_c |a_c(z)|(1-|a_c(z)|)
                    \le 16\bar B
                    =16(b+\mathbb E_{\mathcal A}\delta_\alpha(z)).
                                                                    \tag{2}
$$

## A collision test with two plateaus

Let $0<\eta\le 1/2$ be the absolute constant from the
[small mean test](Hadamard-Collisions.md#a-test-for-signs-of-small-mean).
Use the continuous odd scalar function $g$ which on $[0,1]$ is
zero up to $\eta/4$, one from $\eta/2$ onwards and linear in
between.

Put $r=\lceil Kt\rceil$, $q=2l+r$, with $K$ a sufficiently
large absolute constant. There is a linear map
$R:\mathbb R^N\to\mathbb R^r$ such that
$$
   Rv=0,\qquad
   \#\{c:v_c\notin\{0,\pm1\}\}<r
                       \quad\Longrightarrow\quad v=0.          \tag{3}
$$
In fact for each set $E$ of fewer than $r$ exceptional entries
and each fixed vector $w$ on the other entries with values in
$\{0,\pm1\}$, require injectivity on the span of the coordinate
vectors for $E$ and this $w$ extended by zero. Each such space
has dimension at most $r$ and there are only finitely many,
so a generic real matrix works.

Take independent free bits $Z$ with probabilities $p$ of being
positive, and set $A(p)=\mathbb E_Z a(Z)$. This vector is
continuous and odd under $p\mapsto1-p$. Impose
$$
                         Rg(A(p))=0
$$
with $g$ applied entrywise, together with the $2l$ real equations
from [simultaneous tree collisions](sparse-directions.md#simultaneous-collisions)
for the paid list $\mathcal A$. For each paid choice the free
palettes lift to a tree, edges moving by at most one and tree
distance dominating Hamming distance. The equations for the list
identify the tree barycenters for $p$ and $1-p$ using a planar
drawing of each tree. As in the
[clipping argument](Hadamard-Collisions.md#clipping-the-mean-at-a-simultaneous-collision),
these $q$ continuous odd equations have a common zero with at
most $q$ nonintegral entries of $p$. The same variance bounds
give
$$
     \mathbb E_Z\delta_\alpha(Z)\le\sqrt q
           \quad(\alpha\in\mathcal A),\qquad
     \mathbb E_Z\|a(Z)-A(p)\|_2^2\le 2\sqrt q.                   \tag{4}
$$
For the second bound one uses the variance estimate in every
free tree at $p$, which requires no equality of barycenters.

Every entry with $\eta/4<|A_c(p)|<\eta/2$ has for each realization
of $Z$ either $|a_c(Z)-A_c(p)|\ge\eta/8$ or
$\eta/8\le|a_c(Z)|\le 5\eta/8$. By (2) and (4) the number of
these entries is at most
$$
   \frac{128\sqrt q}{\eta^2}
     +\frac{256}{\eta}(t+\sqrt q).
$$
Since $q\le(K+5)t$, choose $K$ large enough that this is less
than $r$ for every $t\ge1$. All other entries of $g(A(p))$ are
zero or signed units. Now (3) forces $g(A(p))=0$, so every entry
of $A(p)$ has magnitude at most $\eta/4$.

By (4) there is a free vertex $z$ with at most $8\sqrt q/\eta^2$
entries of $a(z)$ larger than $\eta$ in magnitude. The paid
cube at this $z$ satisfies the edge hypotheses of the small mean
test, since the complementary palette extension gives the
intersection and union bounds there. Applying that test gives
$$
                2d+1\le C_0\sqrt t+8\sqrt q/\eta^2=O(\sqrt t),
$$
proving the theorem.

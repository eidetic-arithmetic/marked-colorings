# One axis meeting all interacting pairs

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The cube theorem

On the $n$-cube write $B$ for antipodal reversal, $x^i$ for
flipping bit $i$, and $D_i h(x)=h(x)+h(x^i)$ over $\mathbb F_2$.
For each axis take a bit $f_i$ constant along each edge of
that axis. Let $\delta_i$ be constants with odd sum. Mark some
edges and require the following two support conditions.

* If $r_i=f_i+Bf_i+\delta_i$ is one, the corresponding
  $i$-edge and its opposite are marked.
* If $a_{ij}=D_j f_i+D_i Bf_j$ is one for $i\ne j$, the
  corresponding square has a marked $i$-edge and the opposite
  square has a marked $j$-edge.

**If some axis meets every pair with $a_{ij}$ nonzero, then
at least $2^{n-1}$ edges are marked.** There is no restriction
on the number of axes meeting the central axis, or on the
functions $r_i$. One whole axis of edges attains the bound,
taking all $f_i=0$ and only its own $\delta_i=1$.

The estimate rests on a cube inequality for sets disjoint
from their antipodes. We first give a form not involving
the cube functions $f_i$.

## Edge boundary plus one matching

On a $d$-cube let $P$ be disjoint from its antipodal copy $-P$.
Write $\partial P$ for the set of undirected edges leaving $P$.
For each axis let $t_i$ count edges in that direction from $P$
to $-P$. Then
$$
                    |\partial P|+\max_i t_i\ge 2|P|.            \tag{1}
$$
For $d=0$ the maximum is taken as zero. A coordinate half-cube
gives equality. So does a subcube of codimension two.

### An elementary boundary estimate

Write $N=2^d$. Let $b(t)$ be the least boundary divided by $N$
at density $t$, a dyadic rational. We use
$$
  b(t)=b(1-t),\qquad b(t)=t+\tfrac12 b(2t)\quad(0\le t\le1/2),
  \qquad b(t)\ge\min(2t,1-t)\quad(0\le t\le1/2).             \tag{2}
$$

For completeness the maximum internal edge count at size $m$
is $F(m)$, the sum of the binary digit counts of $0,\ldots,m-1$.
The initial segment attains it by counting lower neighbors.
For the upper bound split at a coordinate into sizes $a\ge b$.
At most $b$ edges join the parts. The needed inequality is
$F(a+b)\ge F(a)+F(b)+b$. For its induction let
$a=2x+r,b=2y+s$ with $r,s$ bits, and use
$F(2x+r)=F(x)+F(x+r)+x$. The case $b=0$ is immediate.
If $r+s\le1$, apply induction to $(x,y)$ and $(x+r,y+s)$,
whose smaller entries total $b$. If $r=s=1$, use $(x+1,y)$
and $(x,y+1)$, whose smaller entries total at least $2y$,
and the recurrence gives the extra one. This proves the
internal edge bound by induction on dimension.

An initial segment of density $t\le1/2$ lies in one half-cube,
giving the recurrence, which is independent of dimension.
The first two identities imply $b(t)\ge t$ for $t\le1/2$,
hence $b(t)\ge2t$ for $t\le1/4$.
For $1/4\le t\le1/2$ apply induction on the dyadic denominator
at $1-2t$. This gives
$b(t)\ge t+\tfrac12\min(2-4t,2t)=\min(2t,1-t)$.

### Proof of (1)

Let $W=2|P|/N$, $L=2|\partial P|/N$, and
$g=1_P-1_{-P}$ on the cube in sign notation. If $L\ge2W$
we are done, so suppose $L<2W$. Then $W>1/2$ by (2).
Put $z=1-W$. Applying (2) to $W/2$ gives
$L\ge W+b(z)$, so $b(z)<W=1-z$. Consequently $b(z)\ge2z$.

Let $M=\max_i|\widehat g(\{i\})|$ for the Fourier expansion
in products of signs under uniform measure. We show
$$
                             L+M\ge 1+W.                      \tag{3}
$$
For $M\ge1/2$, take a maximizing coordinate. The two sections
of $P$ have densities $(W+M)/2$ and $(W-M)/2$ within their
half-cubes, since the first Fourier coefficient is twice the
signed imbalance divided by $N$. The edges in this direction
alone contribute at least $M$ to $L$. Write
$u=W-M$, $v=2-W-M$. Then $0\le u\le v$ and $u+v\le1$.
The two internal boundaries give
$$
 L\ge M+b(u/2)+b(v/2)\ge M+u+\min(v,1/2)\ge M+(3u+v)/2.
$$
Here (2) gives $b(t)\ge\min(2t,1/2)$ on $[0,1/2]$.
The last expression is $1+W-M$, proving (3).

For $M\le1/2$ write $b_i$ for the number of boundary edges of
$P$ in direction $i$. The absolute first coefficient at $i$ is
at most $2b_i/N$ by taking half differences. Thus the total
squared mass on the first level is at most $ML$. Since $g$
is odd with squared norm $W$, all other Fourier mass is on
levels at least three. Therefore
$$
 \sum_S |S|\widehat g(S)^2\ge 3W-2ML .
$$
The left side counts the squared half differences, summed over
directions. In direction $i$ these give $(b_i+t_i)/N$, from
$t_i$ edges between opposite signs and $2(b_i-t_i)$ edges to
the zero set. Hence the sum is $L$ minus half the normalized
boundary of the zero set. It is at most $L-b(z)/2\le L-z$.
We conclude $(1+2M)L\ge3W+z$. For $0\le M\le1/2$,
$(1+2M)(1+W-M)$ is increasing in $M$ and has value $3W+z$
at $1/2$. This proves (3).

Finally in the maximizing direction the larger section of $P$
has density $(W+M)/2$. Its intersection with its reflection
within that half-cube has density at least $W+M-1$. Each
point of this intersection yields an edge from $P$ to $-P$
in the chosen direction. Thus
$2\max_i t_i/N\ge W+M-1$, and (3) proves (1).

## An arbitrary Boolean function

Let $h$ be Boolean on the $d$-cube. A set $S$ of vertices must
contain every $x$ with $h(x)=h(-x)$ and meet every edge on
which $h$ changes. Then
$$
               |S|+|\partial\{h=1\}|\ge 2^d.                 \tag{4}
$$
Indeed put $G=\{h=1\}$ and $P=G\setminus(-G)$. We have
$|\partial P|\le|\partial G|$ by adding the edge boundaries
of the two opposite differences, at most the sum of the
boundaries of $G,-G$ edge by edge. The set $S$ contains all
$2^d-2|P|$ points outside $P\cup(-P)$. It also meets a matching
of $\max_i t_i$ changing edges between the two sides. Apply (1).

## Reducing all the other axes

Call the central axis $c$. For distinct $i,j,k$ off $c$, the
vanishing of their three interactions gives
$$
 D_jD_k f_i=B D_iD_k f_j=D_iD_j f_k=B D_jD_k f_i .
$$
Hence $D_jD_k r_i=0$. For distinct $i,j$ off $c$, the bit
$D_j r_i$ therefore depends on at most $c$. It is antipodally
invariant, hence constant. Moreover $D_j r_i=D_i r_j$ by adding
the two interaction equations. A common value one would make
$r_i$ and $r_j$ each one on half their edges, already giving
the bound. Otherwise every off-center $r_i$ depends on at most
$c$ and is constant by antipodal invariance. A constant one
already requires all edges of that axis marked. We can therefore
assume $r_j=0$ for $j\ne c$.

On each layer of coordinate $c$ the functions $f_j$ for
$j\ne c$ are ordinary edge gradients of a potential $p$.
Indeed $Bf_k=f_k+\delta_k$ for $k\ne c$, so the equations
$a_{jk}=0$ off $c$ give equality of mixed differences.
Integrate on paths, using cancellation of backtracks and
interchange of consecutive different steps.
Then $D_j(p+Bp)=\delta_j$ off $c$, so $p+Bp$ is affine.
Its coefficient in direction $c$ is $\sum_{j\ne c}\delta_j$
by antipodal invariance.

Replace $f_i$ by $f_i+D_i p$ and $\delta_i$ by
$\delta_i+D_i(p+Bp)$. This preserves every $r_i,a_{ij}$ and
leaves just $f_c=h$ on the other $n-1$ bits, with $\delta_c=1$.
Thus
$$
             r_c=h+Bh+1,\qquad a_{cj}=D_j h .
$$
The vertices of this smaller cube representing marked
$c$-edges therefore form a set $S$ as in (4). Each changing
$j$-edge of $h$ gives a different square in axes $c,j$
and requires a marked $j$-edge of its opposite square.
These required $j$-edges are distinct since the $c,j$ squares
partition the $j$-edges. Formula (4) now proves the theorem.

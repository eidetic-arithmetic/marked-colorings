# Three weighted points at every order

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

On the five-sets of $n\ge10$ points with nonnegative integral
weights supported on at most three points, the price of demand
$1+e(S)$ is **$n-8+W$**, where $e(S)$ is the weight in $S$ and
$W$ is the total weight. The upper bound uses an ordinary Kneser
coloring and one star per weight unit.

At ten use complementary pairs. At eleven use Erdős–Ko–Rado,
since $462+210W$ memberships are required and each name supplies
at most 210. We give a single argument for all $n\ge12$.
It uses the signed faces of [alternating pairs](rainbow-pairs.md#signed-faces-and-alternating-words)
with **one extra symbol**. The proof does not require the separate
one-mark, two-mark or small-order three-mark theorems.

## What is needed from the marked sites

Designate three points $i$ of weights $w_i$, allowing zeros, and
let $U$ be the other $m=n-3$ points. Set $p=m-8\ge1$.
Suppose $p+2+W$ names suffice. Choose one name on each ordinary
five-set, and let $P(A)$ consist of the chosen names on the
five-sets of $U\setminus A$. Then
$$
                         |P(A)|\le p+1\qquad (|A|\ge2)
$$
by the demand on the three marks and any two points of $A$.

Write $V_i(X)$ for the palette on a four-set $X\subset U$ extended
by mark $i$, and $K_i(T)$ for the complement of the palette on
a triple $T\subset U$ extended by the other two marks. For disjoint
$X,T$,
$$
 V_i(X)\subseteq K_i(T),\quad V_i(X)\cap P(X)=\varnothing,
 \quad P(T)\subseteq K_i(T),\quad
 |V_i(X)|\ge 1+w_i,\quad |K_i(T)|\le p+1+w_i.
$$
Thus $|P(X)\cap P(T)|\le p$. If a $p$-set $C$ lies in this
intersection, then
$$
                         V_i(X)=K_i(T)\setminus C.             \tag{1}
$$

Call an ordered disjoint pair of four-sets $(X,Y)$ **tight**
if $P(X)=P(Y)=C$ has size $p$. We need three consequences.

1. Two disjoint sets of sizes four and three or four and four
   cannot have the same palette of size $p+1$. In the latter case
   shrink one side to a triple.
2. Each tight pair can be given a sign, reversed on exchanging
   sides, which is constant on keeping one side fixed and varying
   the other through tight pairs. Indeed the vectors
   $V(X)=(V_i(X))_i$ and $V(Y)$ differ. If they agreed, the three
   entries would be pairwise disjoint by comparing opposite sides
   at distinct marks. They would need $W+3$ names outside $C$
   where only $W+2$ exist. Compare the two vectors in a fixed
   total order to give the sign. When $Y$ is fixed, $V(X)$ is
   fixed by (1) using any triple of $Y$. The same holds on
   exchanging the roles.
3. If $A,B$ are disjoint triples with $P(A)=P(B)=D$ of size
   $p+1$, **no tight pair extends them**. Otherwise $C\subset D$,
   and (1) applied to $X,B$ and to $Y,A$ forces the single name
   of $D\setminus C$ in every entry of both vectors. This violates
   disjointness across different marks.

## One extra symbol

We show that these three consequences are inconsistent. This
argument applies to any ordinary proper coloring satisfying the
palette bounds here and [below](#the-last-two-palette-bounds).
It only needs the stated sign rule, without its construction.

Work modulo two. On each nonempty signed face $\sigma=(A,B)$ of
$U$ we want a chain $F_\sigma$ of dimension $d=m-|A|-|B|$,
commuting with reversal and satisfying
$$
                 \partial F_\sigma=\sum_{\rho\gtrdot\sigma}F_\rho
                       \qquad(d\ge1).
$$
The target is the signed complex on the ordinary names and one
new symbol $*$. The permitted signs at $\sigma$ are as follows.

* Use positive names from $P(B)$ and negative names from $P(A)$.
* Allow $+*$ if a positive tight pair extends $(A,B)$ and $-*$
  if a negative tight pair extends it, with extension meaning
  inclusion on each side.

Never use both signs of one symbol in a simplex. The permitted
complex shrinks on enlarging the face. If the two lists of
unsigned symbols differ, it is a cone on any symbol available
in just one sign. Otherwise it has dimension one less than their
common size.

For a nonsmall face (some side has at least five points), use
the [subdivision construction](rainbow-pairs.md#images-of-the-dual-cells)
with ordinary names. Namely, label each nonsmall face by the
signed name of one five-set on the corresponding side, respecting
reversal. Take the image of the subdivided dual cell, so the
zero-dimensional cells map to single vertices.

For small faces work in decreasing order of size. The required
boundary is a cycle in the permitted complex because two-step
enlargements cancel. At $d=1$ it has even augmentation, being
a sum of two vertices. We can always fill in a cone. In all
other cases we show that the common size is strictly less than
$d$, so the boundary chain is zero by dimension.

* At size eight the sides both have size four. Equal ordinary
  lists of size $p+1$ are impossible by consequence 1. At size
  $p$ the pair is tight, so exactly one sign of $*$ is allowed.
  Smaller equal lists admit no $*$ and $d=p$.
* At size seven the same exclusion holds for $p+1$. Every tight
  extension keeps the side of size four fixed, so at most one
  sign of $*$ can occur by consequence 2. Here $d=p+1$.
* At size six we have $d=p+2$. Only equal ordinary lists of size
  $p+1$ with both signs of $*$ could cause trouble. At sizes
  four and two the full side already excludes tight extensions.
  At sizes three and three use consequence 3.
* At size at most five with either side of size at least two,
  one list has size at most $p+2$ including $*$, and $d\ge p+3$.
  For two singleton sides use $|P(A)|\le m-4$ and $d=m-2$.
  For total size one use the bound on that same singleton side.

Choose the fillings in opposite pairs. The whole target has fewer
than $m$ symbols including $*$ by the bounds below. This is impossible
by [alternating-word parity](rainbow-pairs.md#counting-interlacing-pairs).
Explicitly, summing $F_\sigma$ over the $\sigma$ of size $m-d$
alternating from positive gives $x_d$ with
$\partial x_d=(1+\tau)x_{d-1}$. The parity of the number of
alternating terms of either starting sign stays constant. Yet
$x_0$ is a single vertex and $x_{m-1}=0$. This proves the theorem.

## The last two palette bounds

We used $|P(A)|\le m-4$ at a singleton and $|P(\varnothing)|\le m-2$.
Starting with $m-7$ names on every $m-2$ points, two applications
of [palette growth](palette-growth.md#theorem) give $m-6,m-5$
when $m\ge13$. For $m=11,12$ use the first two steps in the
respective groups of the [small table](palette-growth.md#two-smaller-starting-orders).

Here are all small bounds used, including the two earlier orders.

| $m$ | On $m-2$ | On $m-1$ | On $m$ |
|---:|---:|---:|---:|
| 9 | 2 | 3 | 5 |
| 10 | 3 | 5 | 8 |
| 11 | 4 | 6 | 8 |
| 12 | 5 | 7 | 9 |

On eight points with deletion bound two the core deficit
$\sum_c(5-|I_c|)$ for $r$ names is at most $16-3r$.
At $r=4$ this allows at most four units, giving at most
$35+3<56$ sites. At $r=5$ at most one unit remains.
On nine points with deletion bound three, $r\le6$ and equality
leaves at most three units, giving at most $35+5<126$ sites.
Here a core with deficit $j$ allows at most $\binom{N-5+j}j$
sites on $N$ points. Its successive increases are nondecreasing,
so concentrating the units gives an upper bound. For ten points
with deletion bound five the [same small calculation](palette_growth.py)
gives gap 114 for $r\ge9$. Run `python3 -B palette_growth.py`.

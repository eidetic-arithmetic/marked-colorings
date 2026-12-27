# The fifth unit and the common errors of a short pair

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

[First five units](First-Five-Units.md#result) ·
[Many short deficits](Four-Unit-Copies.md#many-witnesses-of-the-deficit) ·
[Density on a growing face](Projected-Deficits.md#a-general-density-principle)

## The third distance

Suppose a coloring on $KG(2n,n-1)$ meets demands $1+e(S)$
using $W+3$ names, with nonnegative integral point weights
of sum $W$. In **every** monotone complementary extension,
the first exchange distance $t$ at which palette distance
exceeds the weight of the symmetric difference by at least five
satisfies
$$
                    \boxed{t\ll\sqrt{n\log(2n+W)}}.              \tag{1}
$$
Together with the [second distance](Projected-Deficits.md#the-second-distance),
this places all three first distances within $O(\sqrt{n\log(2n)})$
for polynomial weights. The bound is sublinear for
$\log(2+W)=o(n)$. We give a finer bound below. The only names
whose number matters there are errors **shared at both ends
of a short deficit, on axes that do not move**.

## Transferring a deficit to every distance scale

Here is a general statement. On the $n$-cube take $N$ binary
labels opposite at antipodes and integral weights $w_i\ge0$
on the axes. Let $\Delta=N-\sum_iw_i\ge1$. Write
$E(u,v)$ for output distance less the weight of the moving
axes. Fix $d\ge1$, $b=\Delta+d-1$, and let $t$ be such that
$$
         E(u,v)\le b\quad(d_H(u,v)<t),\qquad 1\le t\le n.
$$
For fixed $I\subseteq[n]$ of size $h$ let $A$ be any nonempty
subset of the vertices $y$ with $E(y^I,y)\le-d$, and put
$\alpha=|A|/2^n$. Then
$$
       t^2\ll bn+(n-h)\left(\log(2/\alpha)+
                        b\log(2+N/b)\right) .             \tag{2}
$$
All constants are absolute. There is no additional hypothesis
on edges. Complementation gives
$$
                    E(u,v)\ge 1-d\quad(d_H(u,v)>n-t).          \tag{3}
$$

Assume $t\ge2$. Split shortest paths into pieces of length
at most $t-1$, then use complementation to get
$|E|=O(bn/t)$ everywhere. Apply [uniform assignment](Uniform-Owner-Errors.md#a-binary-cube-stability-theorem).
After sign reversals retain at most $w_i$ labels owned by axis
$i$, with shortage $\sigma_i$. Record the errors of these labels
in $T(y)$ and the full values of the others in $H(y)$. Thus
$|T(y)|$, the length of $H$, and $\sum_i\sigma_i$ are each at
most $K=O(bn/t)$. Mark at $y$ the short axes and all owners of
errors, at most $2K$ axes. For the moving set $J$ between $u,v$,
$$
 E(u,v)=d_H(H(u),H(v))-\sum_{i\in J}\sigma_i+
 \sum_{a\in T(u)\triangle T(v)}(1-2[i(a)\in J]),                \tag{4}
$$
where $i(a)$ is the axis owning $a$.

Color the binary words $(H,T)$ of length $N$ so that words at
positive distance at most $b$ get different colors. Greedy
coloring uses at most $\sum_{j\le b}\binom Nj$ colors, whose
logarithm is $O(b\log(2+N/b))$. For $b\le N$ multiply the
summands by $(b/N)^{j-b}\ge1$ and use the binomial theorem.
For $b>N$ use $2^N$.

Fix the bits of $y$ on $I$ so that the density of $A$ in
the remaining $m=n-h$ dimensions is at least $\alpha$.
Here $m\ge t$ by (3). Take a largest color class $B$ in
this restriction, with measure $\beta$ in the $m$-cube.
If $y,y'\in B$ have the same word, all axes of $I$ still move
from $(y')^I$ to $y$. Adding moving axes in (4) with words
fixed cannot increase its value. Hence
$$
                 E((y')^I,y)\le E((y')^I,y')\le-d.
$$
As $d_H((y')^I,y)=h+d_H(y',y)$, (3) gives
$d_H(y,y')\le m-t$.

Delete any set of fewer than $t$ axes and project the members
of $B$ marking none of them. Over a projected vertex any two
such witnesses have word distance equal to excess by (4),
hence at most $b$. Thus they have **the same word** by the
coloring. Use it as identifier with constant rank one. Each
identifier class has projected diameter at most $m-t$ by
the preceding comparison. A single witness preserves the
identifier at the next deletion whenever its marks avoid the
new axis. Apply the [density principle](Projected-Deficits.md#a-general-density-principle)
with $a=t$ on the $m$-cube to get
$$
          t\ll K+\sqrt{m\log(2/\beta)} .
$$
Now $K\ll bn/t$ and
$\log(2/\beta)\ll \log(2/\alpha)+b\log(2+N/b)$.
This proves (2).

For (1) use the [polynomial density of two-unit deficits](Four-Unit-Copies.md#many-witnesses-of-the-deficit).
Equalizing weights by adding stars leaves every excess
unchanged. Remove those extra stars on returning to the
matching cube supplied there. Use as axis weights the sums
of the original weights in the pairs. Thus $N=W+3$, $\Delta=3$,
$d=2$, $h\le2$ and $\alpha\ge n^{-O(1)}$.
This yields $t\ll\sqrt{n\log(2n+W)}$.

## A bound in terms of the names that actually matter

In (2) fix $b$ and use the assignment of (4). Consider the
following family of sets, indexed by the deficit witnesses.
$$
       C_y=\{a\in T(y)\cap T(y^I):i(a)\notin I\}.
$$
Suppose a pool $C$ of $R$ retained names contains $C_y$ for
at least half of $A$. Then
$$
          t^2\ll_b n+(n-h)\log((2n+R)/\alpha).                  \tag{5}
$$
One may replace half by any positive fraction, multiplying
$\alpha$ on the right by that fraction. In the saving
application, if $t/\sqrt{n\log(2n)}\to\infty$, **every**
polynomial pool misses a stationary shared error at almost
every deficit of the polynomial-density matching cube. In fact
the proportion of witnesses it fully covers decays faster
than any inverse polynomial. In (5) no bound on $N$ or
the weights is needed.

Keep the covered witnesses and fix the bits on $I$ as before.
Give every retained name $a$ an independent uniform integer
$g(a)$ in $[2K^2+2]$. Keep $y$ only if for $a\in T(y)$ the
hash $g(a)$ differs from the hash of every **other** name
in $T(y^I)$. Some choice keeps at least half the witnesses,
by a union bound. Write $c(a)$ for the pair $(i(a),g(a))$.

Record the following data on the remaining vertices.

* Record a color of the word $(H(y),T(y)\cap C)$ by the
  distance-$b$ coloring used in (2), now on at most $K+R$
  positions.
* Record a color of the multiset of codes $c(a)$ for
  $a\in T(y)-C$, distinguishing all unequal multisets at
  $\ell^1$ distance at most $b$ in their count vectors.
  Such a coloring with $n^{O_b(1)}$ values exists. For a
  fixed multiset, each unit change has at most
  $2n(2K^2+2)$ possible types including the sign. Sum
  over at most $b$ changes and color greedily.

The largest common class has measure at least
$\alpha(2n+R)^{-O_b(1)}$ in the $m$-cube. On a clean fiber
as in (2) each record forces equality of its underlying data,
since taking the count vector cannot increase distance. Use
these **data themselves** as identifier of rank one.

For two vertices $y,y'$ with identical data write $x=y^I$.
In (4) for $x,y$ first enlarge the moving set to that of
$x,y'$ as before. Then substitute the errors outside $C$
of $y'$ for those of $y$. Pair the removed and introduced
names by equal code. Each introduced name is correct at
$x$ by the hash test at $y$. Hence a substitution at an
owner that now moves cannot increase the expression.
At a stationary owner the removed name too is correct
at $x$, by $C_y\subseteq C$. Thus again $E(x,y')\le-d$.
The diameter and growth argument of (2) proves (5).

For $b=4$, an independent [test moving the owners](Three-Lost-Units.md#the-saturated-rectangle)
gives additional restrictions on such errors from the actual
edge bound. In particular it handles all deficits of four
without any assumption on the pool.

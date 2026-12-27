# Removing moving allowances by fractional folds

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

[Local fitting](Local-Transfers.md#the-local-estimate) · [Correction by contractions](Correcting-Owners.md#a-criterion-in-terms-of-uncancelled-changes)

## The contraction

Work on an arbitrary cube of dimension $n$. Write $x^i$ for
a flip and use ordinary $\ell^1$ distances on real vectors.
Let $F$ be a vector-valued function and $u_1,\ldots,u_n$
nonnegative functions. Suppose that on every edge in direction
$i$ one has
$$
       \|F(x)-F(x^i)\|_1+
              \sum_{j\ne i}|u_j(x)-u_j(x^i)|
           \le 1+u_i(x)+u_i(x^i).                              \tag{1}
$$
Then there is a function $A$, in the convex hull of the
values of $F$, such that
$$
 \begin{split}
             \|A(x)-A(x^i)\|_1&\le1,\qquad
             \|A(x)-F(x)\|_1\le\sum_i u_i(x).                  \tag{2}
 \end{split}
$$
If $F$ transforms by an affine isometry at opposite corners
and each $u_i$ stays fixed, $A$ has the same symmetry as $F$.
Every corner where the sum on the right vanishes is preserved.

There are two constructions. The first removes all allowances
at once. Solve the linear equations
$$
     F(x)=A(x)+\sum_i u_i(x)\big(A(x)-A(x^i)\big).             \tag{3}
$$
The coefficient matrix is strictly diagonally dominant.
At a maximizer of any linear functional on the values of $A$,
the functional takes at least that maximum on the corresponding
value of $F$, proving the convex hull assertion. Uniqueness
gives the symmetry.

Take an edge $x,y=x^i$ of largest distance $L$ for $A$ and a
norm-one linear functional taking value $L$ on $A(x)-A(y)$.
Subtract (3) at $y$ from (3) at $x$ and apply the functional.
The contribution with index $i$ is $(u_i(x)+u_i(y))L$.
For $j\ne i$ the common coefficient $\min(u_j(x),u_j(y))$
contributes a nonnegative quantity since $x^j,y^j$ are
adjacent. The remaining term costs at most
$L|u_j(x)-u_j(y)|$. Thus
$$
    \|F(x)-F(y)\|_1
       \ge L\left(1+u_i(x)+u_i(y)
                      -\sum_{j\ne i}|u_j(x)-u_j(y)|\right).
$$
When the factor in parentheses is strictly positive this
gives $L\le1$. To ensure strict positivity simultaneously,
replace every $u_i$ by $u_i+\epsilon$ and use the same proof.
The solutions converge to (3) by invertibility. This proves
the first bound of (2). The second follows directly from (3).
Equivalently, a chain starting at $x$ stops there with probability
$1/(1+\sum_i u_i(x))$ and moves to $x^i$ with probability
$u_i(x)/(1+\sum_j u_j(x))$. Its mean terminal value of $F$
is $A(x)$.

## One direction at a time

For any chosen $i$, write $h$ for $F$ concatenated with all
$u_j$ for $j\ne i$. Put
$$
 \begin{gathered}
    b_x=u_i(x),\qquad c_x=u_i(x^i),\qquad
    g_x=\frac{b_x}{1+b_x+c_x},\\
     h'(x)=(1-g_x)h(x)+g_x h(x^i).
 \end{gathered}
$$
Retain the transformed components and set the new $u_i$ to
zero. This preserves (1) and moves $h(x)$ by at most $b_x$.
Indeed, on the $i$-edge its distance is divided by
$1+b_x+c_x$. For a transverse edge $x,y=x^j$, measure
distance in $h$ omitting the component $u_j$, writing this
distance as $d_j$. By (1) at the near and far edges,
$$
 \begin{aligned}
 d_j(h'(x),h'(y)) \le {}&
  (1-g_x)\big(1+u_j(x)+u_j(y)-|b_x-b_y|\big)\\
 &+g_x\big(1+u_j(x^i)+u_j(y^i)-|c_x-c_y|\big)\\
 &+|g_x-g_y|(1+b_y+c_y).
 \end{aligned}
$$
The last term is at most
$(1-g_x)|b_x-b_y|+g_x|c_x-c_y|$. The resulting bound uses
$u'_j(x)$ and $(1-g_x)u_j(y)+g_x u_j(y^i)$.
To use the correct new $u'_j(y)$ as well, keep the omitted
coordinate in the last difference estimate. Explicitly the
last line, before replacing its distance by $1+b_y+c_y$,
is at most
$$
  |g_x-g_y|\big(1+b_y+c_y-|u_j(y)-u_j(y^i)|\big).
$$
The reserved term covers precisely the possible loss in
changing $g_x$ to $g_y$ at $y$. This proves (1) for $j$.
Finally the movement bound follows from $g_x(1+b_x+c_x)=b_x$.

Iterate in any order. At each step the movement of $F$ plus
the increases of all remaining $u_j$ together is bounded by
the removed $u_i$. Thus (2) follows by telescoping. The
procedure also works on any partial list of directions.
In that case the movement of $F$ plus the final total of
remaining allowances is at most the initial total at the
same corner.

## Application to antipodal palettes

For the [matching cube](Residual-Potentials.md#pointwise-separation-without-consistent-assignments)
write the palette in bits and designate $s$ labels per point,
all disjoint, comparing each to either orientation of the
point indicator. Let $F$ contain all other bits and $u_i$
count errors on the labels owned by pair $i$. On a flip of
$i$, the moving labels use $2s$ changes minus the number of
their error changes. The latter is at most $u_i(x)+u_i(x^i)$.
Other designated labels change at least
$\sum_{j\ne i}|u_j(x)-u_j(x^i)|$ times. The original bound
$2s+1$ gives (1). The same proof works with missing
designations by adding a constant half the number missing
in pair $i$ to its $u_i$.

On the full cube with all designations, $F$ has length
$\Delta$, $F(-x)=\mathbf1-F(x)$ and $u_i(-x)=u_i(x)$.
Consequently $A$ takes values in $[0,1]^\Delta$ and
$A(-x)=\mathbf1-A(x)$. The orientations can always be
chosen to preserve any one specified corner and its opposite.
More generally a set of corners is preserved if for each
designation the point indicator and the designated bit have
constant difference modulo two on this set.

Neither construction asserts that the resulting values are
binary or that the map is common to different matchings.
For example, if all $u_i$ are the constant one, (1) allows
the cube identity for $F$, and (3) shrinks its centered
version by a factor of three. In an application with many
errors, (2) alone may lose the full antipodal distance.

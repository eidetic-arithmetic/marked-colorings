# Counting the sites of a specified color

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Two singleton colors are necessary

Partially color the five-sets of twelve points with three colors,
using different colors on disjoint sites. Suppose the misses
are pairwise intersecting. Give them color 4. A rainbow
four-set $A$ has all four colors among its extensions, and
$P_i(A)$ is the set of exterior points extending it in color $i$.
Use the [components under reversible transitions](Separated-Four.md#the-test).
A color is a **singleton at $A$** when $|P_i(A)|=1$.

**If in one component at most one color is ever a singleton,
there are at least 90 misses.** Any of the four colors can be
the exceptional one. This does not need odd interlacing parity
in the component or any hypothesis on blank six-sets.
In fact at a transition from a balanced member to an unbalanced
one we locate two distinct singleton colors among neighbors of
the balanced member.

We first prove the needed estimate in one fewer color.
It controls the number of distinct sites of a single specified
color even when several rainbow sets can contribute the very
same site.

## A prescribed shadow on eleven points

Let $\mathcal R$ be a nonempty family of four-sets on eleven
points. Give **all their five-set extensions** a consistent
proper three-coloring. Suppose every member has exterior
part sizes $3,2,2$ in some order, and that for every $A$
and every choice $t_i\in P_i(A)$ the complementary four-set
$$
                 B=U\setminus(A\cup\{t_1,t_2,t_3\})
$$
is in $\mathcal R$, with $t_i$ of color $i$ at $B$.
For a prescribed color, say 3, put
$$
       F(A)=\{A+t:t\in P_3(A)\},\qquad
                \mathcal F=\bigcup_{A\in\mathcal R}F(A).
$$
Then **$|\mathcal R|\ge90$ and $|\mathcal F|\ge90$**.
Equality in the second bound forces the product on blocks
of sizes $5,3,3$, with the extensions colored by the block
of the added point. The result is sharp for every choice
of the distinguished color.

Here is the main inequality. Write $s_i(A)=|P_i(A)|$,
$h(A,X)=|F(A)\cap F(X)|$ and $d(Y)$ for the number of
$A$ with $Y\in F(A)$. Then
$$
 \left(\sum_A s_3(A)\right)^2
   =\sum_{A,X}s_3(A)s_3(X)
   \ \ge\ 90\sum_{A,X}h(A,X)
   =90\sum_{Y\in\mathcal F}d(Y)^2.                         \tag{1}
$$
Since $\sum_A s_3(A)=\sum_Yd(Y)$, Cauchy–Schwarz gives
$|\mathcal F|\ge90$. The bound on $|\mathcal R|$ follows
from the [reversible product inequality](Rainbow-Fans.md#a-product-bound-for-reversible-choices).

## An integer certificate for (1)

Take the [ordered intersection matrix](Signed-Pairs.md#ordered-pairs-of-vertices)
$M=(r\mid p)$ of $A,X$, with row groups
$A,P_1(A),P_2(A),P_3(A)$ and analogous column groups for $X$.
Keep color 3 last throughout. Put $s=(s_i(A))_{i=1}^3$.
The number $h(A,X)$ equals $s_3(A)$ on the diagonal, $r_3$
when $r_0=3$, and zero otherwise. Indeed two different
four-sets with a common extension must have union of size five,
and that site occurs for both precisely when its color is 3.

For a transition $X\to Y$ let $t_i$ be the **row group number**
of its chosen representative of color $i$. The vector $v$
of row counts of $Y$ and the number of such choices are
$$
      v_j=(4,s)_j-r_j-\#\{i:t_i=j\},\qquad
                        \prod_{i=1}^3p_{t_i i}.
$$
The [table](rainbow_shadow.txt) gives a common denominator
60, then lines $s,r,v,t,w$ with vectors as digit strings.
Use $w/60$ at $(s,r,v,t)$ and its negative at $(s,v,r,t)$,
adding all contributions. The sum of these charges over
transitions at $X$ gives $Q(M)$. For every fixed $A$ its
sum over $X$ vanishes by reversibility.

Average $Q$ over transposition of the matrix and simultaneous
permutation of the first two colors on the rows and columns.
The result $\bar Q$ still sums to zero over all ordered pairs.
The [checker](rainbow_shadow.py) verifies
$$
           s_3(A)s_3(X)-90 h(A,X)\ \ge\ \bar Q(M).             \tag{2}
$$
It uses the [same necessary restrictions](Signed-Pairs.md#ordered-pairs-of-vertices)
on equal, disjoint, one-exchange and two-exchange pairs. There is
no sorting requirement on either profile. With assertions enabled
run the following in this directory.

~~~sh
python3 -B rainbow_shadow.py
~~~

Of 3,588 ordered matrices exactly 36 are tight after multiplying
by 240. Every tight matrix satisfies $r_{1:}=p_{0,*}$ and has
no off-diagonal entries in the three-by-three color submatrix.
In particular summing (2) gives (1).

At equality for $\mathcal F$, every pair must be tight. Thus
the profiles agree throughout and a point has one fixed color
wherever exterior. Every point is exterior somewhere by taking
a transition. For color $i$ the two exterior parts on a transition
cover the block of points of that color, sharing exactly one
representative. Its size is $2s_i-1$. Each member takes $s_i-1$
points from this block. There are just $10\cdot3\cdot3=90$
such members, so the first bound gives the full product.
Conversely these choices are reversible. Its color-3 shadow
changes the selection size in block 3 from $s_3-1$ to $s_3$,
preserving the count of 90.

## Two opposite choices at a balanced member

Return to the four colors on twelve points. At a balanced
member $A$ each part has size two. A transversal $B$ and
the other four exterior points $C$ are both neighbors of
$A$. At $B$ the points in $C$ give one of each color,
and conversely. If $B$ is unbalanced, two points of $A$
receive a common color $i$ at $B$. Then $i$ is a singleton
at $C$. Indeed a site $C+x$ with $x\in A$ avoids at least
one of the two witnesses at $B$. Now $C$ is unbalanced
too. A doubled color at $C$ on $A$ must be different from
$i$ and is a singleton at $B$.

Hence if just one color may be a singleton, either every
member of the connected component is balanced or none is.
In the first case apply the [balanced component theorem](Paired-Rainbows.md#the-sharp-ninety-for-a-balanced-component).
In the second case the permitted color is a singleton at
every member, with all other part sizes $3,2,2$. Its point
is constant on a transition, hence throughout. Delete this
point. The family is now a reversible three-color system as
in (1). If the deleted color is 4, restoring the point to
each of the at least 90 members gives distinct misses.
Otherwise the prescribed shadow of color 4 already supplies
at least 90. This proves the assertion.

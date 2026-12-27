# Two shadows of an active component

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## What a missing swap costs

Assume the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Take a component $J$ of active misses under swaps. Use its
[product decomposition](Full-Factor.md#the-product)
$$
                  C=R\cup Y_1\cup Y_2\cup Y_3,
          \qquad Y_i\in F_i\subseteq\binom{S_i}{b_i}.
$$
Here $S_i$ is the union of the exterior classes of color $i$,
of size $b_i+s_i$ with $s_i\ge1$ the exterior class size.
The sets $S_i$ and the fixed set $R$ partition the ground set.
The factors $F_i$ are connected under single exchanges and
have empty intersection by the definition of $S_i$.
Write $r=|R|$, $f_i=|F_i|$, and
$$
 G_i=\{W\notin F_i:W\text{ differs from a member by one exchange}\},
 \qquad D_i=\{Y_i+t:Y_i\in F_i,\ t\in S_i-Y_i\}.
$$
Put $g_i=|G_i|$, $d_i=|D_i|$. Superscript $c$ on a family
means take complements **within its own block**.

The following are families of misses, with independent choices
in the indicated blocks.

1. For each $i$ take $G_i^c$ on block $i$, $D_j^c$ on each
   other block $j$, and no point of $R$.
2. Take $D_j^c$ in all blocks and one arbitrary point of $R$.
3. For each $i$ such that no partial list of **all** missed
   replacements in $J$ has color $i$, take $G_i$ on block $i$,
   $F_j$ on the others, and all of $R$.

The first two families have total size
$$
               \sum_i g_i\prod_{j\ne i}d_j+r\prod_j d_j.
$$
The families in 3 are inactive, and so are the corresponding
families in 1. They give $g_i\prod_{j\ne i} f_j$ additional
sites per eligible color before checking overlap with 1 and 2.
At least two colors are eligible by the
[partial list theorem](Partial-Lists.md#one-color-for-all-partial-lists).
**There is no restriction on inactive misses.**

## Proof

For 1 choose $W=Y_i-x+t_i\in G_i$. Choose $Y_j,t_j$ for
the other blocks to realize the given members of $D_j$.
The exchange $C-x+t_i$ cannot be active, since then it
would be in $J$. Thus with $B$ the complement of $C$ and
the three representatives, $B+x$ is missed by the
[three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
This is the desired site. The same argument with $x\in R$
works for 2, since no swap can remove that point.

For 3 fix an eligible color $i$. At any member $C$ every
$x\in Y_i$ has the full list $M_x(C)=S_i-Y_i$ of missed
replacements. Indeed take a swap path from $C$ to a member
omitting $x$, possible since $F_i$ has empty intersection.
By [commutation](Partial-Lists.md#propagation-across-other-colors)
move all color $i$ steps first. They must already remove $x$
since points in $S_i$ never change on steps of another color.
On a color $i$ step $C\to C'=C-y+t$ that keeps $x$,
$$
            C'-x+y=C-x+t.
$$
The left site is missed exactly when the new list contains
color $i$, and the right site exactly when the old list
contains color $i$, by eligibility. Thus a first step at which
$x$ itself is removed requires its original list to contain
color $i$. This proves fullness. Hence the site $C-x+t_i$
in the proof of 1 is inactive, and $B+x$ is inactive as well.

## Components without a crossing

Call $J$ terminal if it has no crossing. This means every
$M_x(C)$ is full in some color throughout the component.
All three colors are eligible. Every point $x\in R$ has a
full list, containing only inactive exchanges. Therefore
the second family above is inactive too.

At $C$ let $c_i$ count the points of $R$ whose list has
color $i$. Then $\sum c_i=r$ and $b_i+c_i\le4$, since
$C+t_i$ must have a colored facet. In addition to the
individual exchanges of 3, deleting a point of $R$ gives
at least
$$
       \left(\prod_j f_j\right)
           \min_c\sum_i\frac{c_i s_i}{b_i+1}                  \tag{1}
$$
distinct inactive sites, with the minimum subject to these
constraints. Indeed a result of adding in block $i$ can
arise at most $b_i+1$ times, by removing the added point
and restoring the unique missing point of $R$. Weight each
exchange accordingly and sum over $J$. These sites occur
in the three count profiles $b+e_i$ on the blocks with
$r-1$ points of $R$. When combining lower bounds always
check for equal count profiles before adding.

There is a complementary restriction from the **colored**
exchanges. For any distinct $i,j,k$ the sites taking
$D_i$ on block $i$, the lower shadow of $F_j$ on block $j$,
$F_k$ on block $k$ and all of $R$ have color $i$. Indeed
delete a point in $Y_j$ and add in block $i$ at the relevant
member of $J$. Its full list of color $j$ precludes a miss.
This restriction only needs eligibility of $j$.

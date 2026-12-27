# The moving block at a crossing

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A transfer with inactive exchanges allowed

Use the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy).
Let $C=A+x,D=B+x$ be active misses in a crossing, with
$A,B,\{x\},T$ partitioning the twelve points. Here
$T=\{t_1,t_2,t_3\}$ and $A+t_j,B+t_j$ have color $j$.
Suppose the components under active swaps at $C,D$ have
different colors $i,h$ for their partial lists of **all**
missed exchanges, as in the
[partial list theorem](Partial-Lists.md#one-color-for-all-partial-lists).
If a component has no partial list one can use any color
for it in this hypothesis.

Split $C$ into three kinds of points according to $B+z$:
$$
 Z_C=\{z:B+z\text{ active}\},\quad
 H_C=\{z:B+z\text{ inactive}\},\quad
 R_{C,j}=\{z:B+z\text{ of color }j\}.
$$
Define the corresponding subsets of $D$ using $A+w$.
Both $Z$ sets contain $x$. Write $W=Z_C\cup Z_D$.

**Theorem.** One may redistribute $W$ arbitrarily between
$Z_C-x,Z_D-x$ and the common point, keeping their sizes,
all other parts of the displayed decompositions and the
representatives fixed. All these distributions are crossings
in the original components. In particular if $u=|Z_C|$,
$v=|Z_D|-1$, the components have at least
$\binom{u+v}{u},\binom{u+v}{v+1}$ members respectively.
These are counts of active misses.

The block here involves **only active extensions**. The result
recovers the moving block of a
[transfer in a closed system](Monochrome-Swaps.md#counting-the-layers)
without assuming closure.

## Synchronizing the lists

Write $M_z(C)$ for all missed replacements, $L_z(C)$ for
the active ones. At any $z\in Z_C$, $M_z(C)$ misses $T$
by the [three-way rule](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
It is empty or a partial list of color $i$. Similarly at
$D_z=B+z$, deleting $z$ gives an empty or partial list of
color $h$, since $A_z=C-z$ satisfies $A_z+t_j$ colored $j$.
In particular for $z'\in Z_C-z$ the swap $z\to z'$ at $D_z$
is of color $h$.

**All $z\in Z_C$ have identical $M_z(C)$ and identical
$L_z(C)$.** Indeed take $w\in B$ of exterior color $i$ at $C$.
Using $w$ instead of $t_i$ as representative, we have
$$
 w\notin M_z(C)\iff D_z-w+t_i\text{ is active}.
$$
The right side concerns a swap of color $i$. It is unchanged
under $D_z\to D_{z'}$ by
[commutation](Partial-Lists.md#propagation-across-other-colors),
since $h\ne i$. This gives equality of the $M$ lists.

Now suppose $w\in L_z(C)$. At the active $C'=C-z+w$ keep
the original $T$, with opposite four-set $B'=B-w+z$.
These are valid representatives by the
[exterior color rule](Partial-Lists.md#moving-a-representative).
Since $w\in M_{z'}(C)$, the site $C'-z'+z$ is missed.
The extension color of $z$ at $C'$ is $i$. Thus $C'-z'+t_h$
is colored, and $B'+z'$ cannot have color $h$. But
$B'+z'=D_{z'}-w+z$ can only use $h$ if colored. It follows
that this site is missed. At $D_{z'}$ the second active
condition now gives $D_{z'}-w+t_i$ colored $i$.
Applying the three-way rule at $C$ with $w$ as representative
instead of $t_i$ shows $w\in L_{z'}(C)$, as claimed.

## Redistributing the block

To change the common point $x$ to $w\in Z_D-x$ keep $D$
and $A$ fixed, replacing $C$ by $A+w$, and $B$ by $D-w$.
The $D$ decomposition is unchanged. On the other side the
active and inactive extensions of $D-w$ in $C-x$ are
$L_w(D)$ and $M_w(D)\setminus L_w(D)$ respectively. By
synchronization at $D$ these are $Z_C-x$ and $H_C$. The
remaining extensions in $C-x$ keep their colors since any
colored one uses its extension color at $D$. Thus everything
outside $W$ is fixed. The reverse-side move works identically.
Both moves are swaps between active misses. Exchanges with
a common point generate all distributions, proving the theorem.

## The third color

Let $k$ be the remaining color. Put
$K=R_{C,k}\cup R_{D,k}\cup\{t_k\}$, $p=|R_{C,k}|$,
$q=|R_{D,k}|$. The two lower bounds in the theorem can
also be multiplied by $\binom{p+q+1}p,\binom{p+q+1}q$
respectively.

Indeed at $C$ the exterior class of color $k$ is precisely
$R_{D,k}+t_k$. The other exterior points in $D-x$ with missed
extension of $A$ lie in $M_x(C)$ of color $i$.
Every $z\in R_{C,k}$ has a swap to $t_k$, hence its $M_z(C)$
is full since $i\ne k$. For any representative $w$ of color
$k$, use that $w\notin M_x(C)$ to cross at $x$ with the new
representatives. The new opposite four-set $B'$ satisfies
$B'+x$ active. Also $B'+z$ cannot be active since
$w\in M_z(C)$. If it were inactive, the
[rainbow four-set lemma](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension)
would give extension color $k$ to $z$ at $B'+x$. But $B'+z$
is a missed exchange on deleting $x$, whose list at $B'+x$
misses the new transversal and so has color $h\ne k$.
Thus $B'+z$ has color $k$.

Consequently the representative $t_k$ can exchange places
with any point of $R_{D,k}$, keeping all of $R_{C,k}$ colored
as before. Outside class $k$, the $C$-side statuses are unchanged
by the three-way rule since their lists do not meet this class.
The $D$-side statuses follow immediately with $A$ fixed.
Symmetrically $t_k$ can exchange places with any point of
$R_{C,k}$. This realizes all distributions of $K$ independently
of the distributions of $W$.

## Counting inactive neighbors as well

For the remaining blocks put
$$
\begin{array}{lll}
 p_i=|R_{C,i}|,& q_i=|R_{D,i}|+b,& b=|H_D|,\\
 p_h=|R_{C,h}|+a,& q_h=|R_{D,h}|,& a=|H_C|.
\end{array}
$$
The following are lower bounds on the numbers of misses
obtained on the two sides:
$$
\begin{aligned}
 N_C&=\binom{u+v}{u}\binom{p+q+1}{p}
       (1+p_i(q_i+1-b))(1+p_h(q_h+1)),\\
 N_D&=\binom{u+v}{v+1}\binom{p+q+1}{q}
       (1+q_h(p_h+1-a))(1+q_i(p_i+1)).
\end{aligned}
$$
**Add these bounds** if $(u,p,p_i,p_h)\ne(v+1,q,q_i,q_h)$.
In the other case take their maximum.

Fix the distributions of $W,K$ and consider $C$.
For $z\in R_{C,i}$ there is a swap to every
$w\in R_{D,i}+t_i$. Indeed use $w$ as representative,
getting $B'$ opposite $C$ and $D'=B'+x$ active.
The extension color of $z$ at $D'$ is still $i$ since
$D'$ is equal or adjacent to $D$. But $M_x(D')$ is empty
or of color $h$. Hence $B'+z$ has color $i$, proving the
swap. With $z$ as the new representative in place of $w$,
this gives another crossing between $C-z+w$ and $D'$.

Every point $y\in R_{C,h}\cup H_C$ had $t_h\in M_y(C)$.
This follows for the inactive extensions by the rainbow
four-set lemma at $B$, since $M_x(D)$ is empty or of color
$h$. Changing the representative of color $i$ keeps the
status of $B'+y$ unchanged by the three-way rule, since
$t_h$ has not moved. Thus $t_h$ still belongs to the
corresponding list after the swap, with opposite four-set
$B'$ unchanged. The list is therefore **full** in color $h$
both before and after the swap, by the partial list theorem
in the component of $C$. This gives the factor
$1+p_h(q_h+1)$ of misses for each of the $1+p_i(q_i+1-b)$
active choices just proved, including the original one.

The other side works symmetrically. The four blocks used
for counting are $W,K$ and
$$
             R_{C,i}\cup R_{D,i}\cup H_D\cup\{t_i\},
       \qquad R_{C,h}\cup R_{D,h}\cup H_C\cup\{t_h\}.
$$
They are fixed throughout the construction. On either side
the choices in them are independent and distinct, and the
two displayed count profiles ensure disjointness when they
differ. This proves the bounds.

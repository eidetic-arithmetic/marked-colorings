# Partial exchange lists without a degree bound

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## One color for all partial lists

Use the [two active conditions](Closed-Swaps.md#a-sharp-bound-without-active-privacy)
on a partial proper three-coloring of the five-sets of twelve points.
There is **no condition on inactive misses**, including six-set
coverage away from the active misses. For an active miss $C$ write
$P_i$ for its exterior points of extension color $i$. All three
classes are nonempty, since the three edges of a rainbow triangle
force distinct extension colors. For $x\in C$ let
$$
             M_x=\{t\notin C:C-x+t\text{ is missed}\}.
$$
If nonempty this is contained in one $P_i$. Call the list partial
when $\varnothing\ne M_x\subsetneq P_i$.

**Theorem.** At $C$ all partial lists have the same color.
Even in an entire connected component of active misses under
single exchanges, at most one color has partial lists.
Here $M_x$ includes the exchanges leading to **inactive** misses.
In particular we do not assume that the
[swap and crossing rule](Closed-Swaps.md#a-cycle-of-actual-transitions)
closes. The conclusion extends the
[one-color restriction](Monochrome-Swaps.md#products-of-swap-components)
to precisely these lists.

## A rainbow four-set with both kinds of missed extension

Choose $T=\{t_1,t_2,t_3\}$ with $t_i\in P_i$, and write
$B=U\setminus(C\cup T)$. Then $B+t_i$ has color $i$ by the
first active condition, using the exterior pair of the other
two representatives. For $x\in C$, set $A=C-x$. There are
exactly three possibilities.

| Status of $B+x$ | Statuses of the $A+t_i$ |
|---|---|
| Active | All colored $i$ at $t_i$ |
| Color $i$ | $A+t_i$ active, the others colored as indicated |
| Inactive | One $A+t_i$ inactive, the others colored as indicated |

Indeed each $A+t_i$ is either colored $i$ or missed, at most one
is missed, and three colors force an active miss opposite them.
If $B+x$ has color $i$ then $A+t_i$ must be missed and is active
by the three extensions of $B$ using $x$ and the other two
representatives. If both $B+x,A+t_i$ are missed, their unused
pair has two different extension colors at both ends, precluding
activity by the first condition.

**Lemma.** Suppose $B+z$ is active and $B+x$ inactive. If
$A+t_i$ is the inactive site in the table, the extension color
of $x$ at $B+z$ is $i$.

To see this, suppose that color were $j\ne i$, and let $k$ be
the remaining color. At $B+z$ the representatives $t_i,t_j,t_k$
have their indicated colors. Put $W=C-\{x,z\}$. By the exterior
pairs $x,t_k$ and $x,t_i$ at $B+z$, the sites
$$
                       W+t_j+t_i,\quad W+t_j+t_k
$$
have colors $i,k$ respectively. But $W+t_j+z=A+t_j$ has color
$j$. These three extensions of $W+t_j$ make $B+x$ active,
a contradiction.

Equivalently take **any** four-set $B$ with all three colors
on its extensions and at least one active extension. Denote its
colored points by $R_1,R_2,R_3$ according to color, its active
points by $Z$ and its inactive ones by $H$. If $H$ is nonempty,
there is a **single** color $i$ such that for every transversal
$T$ of the $R_i$ and every $x\in H$,
$$
          U\setminus(B\cup\{x,t_j,t_k\})
               \text{ is inactive},\qquad \{i,j,k\}=\{1,2,3\}.
$$
Indeed $C=U\setminus(B\cup T)$ is active, with these three
representatives, by the three colors at $B$. The lemma fixes
the index independently of $T$. It is independent of $x$ as
well, by the second active condition on deleting $z$ at $B+z$
for any $z\in Z$.

## Moving a representative

Adjacent active misses $C,C'=C-y+t$ have the same exterior
colors on common exterior points, with $t$ replaced by $y$
in its class. Indeed $C+t=C'+y$ gives that class, say $j$.
For any exterior $u$ of color different from $j$, the site
$C-y+u$ is colored by the second condition, giving the same
color at $C'+u$. Reverse the argument for equality of the
remaining classes.

Suppose now that $B+z$ is active. This means $T$ avoids $M_z$.
Changing a representative to another point of the same class
outside $M_z$ keeps $B+z$ active, and its exterior colors on
$C-z$ stay unchanged by the preceding observation. For $x\ne z$
in $C$, if $M_x$ contains a point of $P_i$ outside $M_z$,
then **the extension color of $x$ at $B+z$ is $i$**. Indeed
move $t_i$ to this point. By the table the new $B+x$ either
has color $i$, or is inactive and the lemma gives the same
conclusion.

Two partial lists $M_x,M_z$ of distinct colors would admit a
transversal avoiding both. Thus $B+x$ and $B+z$ are active.
By the observation just proved the palette of $B+x+z$ must
be the color of $M_x$, and must also be the color of $M_z$.
This proves the first assertion of the theorem.

## Propagation across other colors

Call $y\to t$ a swap if $C-y+t=C'$ is active. If $t\in P_j$
and $M_x$ is a partial list of color $i\ne j$, then **the
entire list $M_x$ is preserved by this swap, including the
active or inactive status of each exchange in it**.

Indeed $x\ne y$. Choose $T$ containing $t$ and avoiding $M_x$.
After the swap the representatives for $C'$ replace just $t$
by $y$, with $B$ unchanged. Since $B+x$ is active, the new
list avoids these representatives. Varying them, we see that
it omits $y$, all of $P_i\setminus M_x$, and the whole third
class. Now choose $t_i\in M_x$ instead. The same $B+x$ on
both sides of the swap is colored $i$ or inactive. In either
case the table forces $t_i$ into the new list, with its original
status, since the other two representatives are excluded.
The second active condition precludes any further entries.

For clarity, swaps of different colors commute even with inactive
misses present. Choose a transversal containing both added points.
The two deleted points are distinct by the second condition.
By the table the extensions of $B$ by these points have the two
swap colors. Together with the third representative this gives
a rainbow, so the simultaneous exchange is active. Applying
this to an inverse swap also allows interchanging any two
successive swaps of different colors.

Suppose two misses in a component have partial lists of colors
$i,j$ respectively, with $i\ne j$. Reorder a path between them
so all color $i$ swaps come last. At the intermediate miss the
first partial list persists by forward propagation over the
initial swaps. The second partial list persists by backward
propagation over the final swaps. This contradicts the first
assertion, completing the proof.

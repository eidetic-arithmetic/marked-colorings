# Exchange lists from components at one face

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## A list theorem without a swap condition

Partially color the $k$-sets on $2k+2$ points with three
colors, different on disjoint sets, where $k\ge2$. At
a missed $C$ label each pair of exterior points with the
color of the other $k$ exterior points, blank at a miss.
Call $C$ active if some triangle is rainbow. Assume only
that at every active $C$ each exterior point sees two
labels and any two points missing different labels have
a labeled pair. Use the missing labels as exterior colors.

A state at $C$ chooses representatives $T$, one point of
each exterior color, and has opposite set
$B=U\setminus(C\cup T)$ of size $k-1$. Thus $B+u$ has the
color of $u$ for each $u\in T$.

Fix a $(k-1)$-set $A$, write $W=U\setminus A$ and put
$C_t=A+t$. Form a graph on the $t$ with $C_t$ active.
Join $t,u$ when $C_t,C_u$ have states with the same $B$.
These are the [effective exchanges](Effective-Swaps.md#the-exchange-rule).
Take any connected component $Z$ of this graph.

**The following statements hold even when effective
exchanges fail to preserve the exterior classes.**

1. Each $v\in W\setminus Z$ has the same exterior color
   at all $C_t$, $t\in Z$. Write $S_i$ for the three
   resulting classes of points outside $Z$.
2. At $C_t$ the exact list for the deletion of $t$ is
   $Z-t$, in the sense that for every state
   $$
                B+t\text{ is colored}
                \quad\Longleftrightarrow\quad
                T\cap Z\ne\varnothing.                       \tag{1}
   $$
   The list can use several colors. An individual point
   on it need not be joined to $t$.
3. Let $p_t$ be the product of the exterior class sizes
   at $C_t$ and put $p=|S_1||S_2||S_3|$. The states in
   this component use exactly
   $$
                      \frac{\sum_{t\in Z}p_t+|Z|p}{2}          \tag{2}
   $$
   different opposite sets. Among those sets exactly
   $|Z|p$ occur just once, and all others occur twice.
   The missed $B+t$ are exactly the $p$ sites $W\setminus T$
   with $T$ a transversal of the $S_i$.

The pair colors between points of $Z$ are symmetric.
Together with the three external classes they determine
the whole state incidence at this face.

## Proof

Write $c(t,u)$ for the exterior color at $u$ for $C_t$.
If $C_u$ is also active, the colors in both directions
agree by the opposite palette of $A+t+u$. A shared $B$
between $C_t,C_u$ has the four points $t,u,v,w$ outside
$A\cup B$. On the extensions of $B$ by these points the
colors at $t,u$ are equal, say $i$, and those at $v,w$
are the two remaining colors. Thus these last two points
have unchanged colors in the two exteriors. Conversely
two points retaining the two other colors give a shared
$B$ by the cross labels. In particular, when $B+t$ is
colored at a state of $C_t$, replacing the representative
of this color by $t$ gives a shared state at the
corresponding active extension of $A$. Indeed the three
colored extensions of $B$ both prohibit coloring that
extension of $A$ and give a rainbow triangle there.

Consider an edge $tu$ of color $i$. A point $v$ changing
color must use $i$ at one end, by comparing the label
at $W\setminus\{t,u,v\}$ at both ends. Say it changes
from $j$ at $C_t$ to $i$ at $C_u$. Take a shared point
$w$ of the third color. For $B=W\setminus\{t,u,v,w\}$
the pair $v,w$ at $C_u$ forces $B+t$ to have color $j$.
Thus $t,v$ are joined. A point changing in reverse
is likewise joined to $u$. Consequently every point
changing color is in $Z$, proving the first assertion.

We already saw that a colored $B+t$ uses an exchange to
one of the representatives. To prove the converse in (1),
let $u\in T\cap Z$, with $T=\{u,v,w\}$. Write $i,j,l$
for their respective colors at $C_t$. Comparing the pairs
with $t,u$ shows
$$
                  c(u,v)\in\{i,j\},\qquad
                  c(u,w)\in\{i,l\}.
$$
If they differ then $B+t$ is colored by the pair $v,w$
at $C_u$. Otherwise both equal $i$. Both $v,w$ have
changed their colors, hence lie in $Z$ by the first
assertion. The edge $vw$ cannot have color $i$, since
the triangle $t,v,w$ cannot be rainbow in the pair
colors. Indeed two distinct pair colors at $t$ force the
third label on $W\setminus\{t,v,w\}$, excluding that color
on $vw$. Thus at $C_v$ the pair $u,w$ has distinct
exterior colors and gives a color on $B+t$ after all.

This proves (1). There are $p_t$ states at $C_t$, of
which $p$ use only external representatives. A colored
$B+t$ gives precisely two states using $B$ at this face,
since among the four points outside $A\cup B$ there
is one repeated color. When $B+t$ is missed there is only
one state. The count (2) follows.

## A list larger than the set of neighbors

Here is an example at $k=5$, without a restriction on
the number of misses. Split $W$ into a four-set $Z$ and
four external points. Give the edges of a path on $Z$
color 1 and the other three pairs color 2. Color the
five-set $W-T$ by the following rule for triples $T$.

* For three points in $Z$, use color 3.
* For two points in $Z$, use the other of colors 1 and 2
  from the pair color of those points.

Leave all other sites missed. The colored sites intersect
since all lie in $W$. An active site has $A$ inside it,
since its three differently colored witnesses are inside
$W$ and their union has size seven. The active sites are
exactly $A+t$ with $t\in Z$. Indeed a point outside $Z$
gives only labels 1 and 2, while at each $t\in Z$ the
exterior colors are the pair colors on $Z-t$ and color
3 on all four external points. Each exterior vertex sees
two labels and the cross pairs are labeled, as required.

In path order $1,2,3,4$ the pairs $12,13,24,34$ are
effective. For the two ends $1,4$, the exchange color
is 2 and there is no common neighbor of color 1. Thus
the whole of $Z$ is one component, but the ends are
not joined.

## Global counts

Now connect active misses on all faces by effective
exchanges. Fix one global component $J$ and let $R$ be
the common intersection of its members, $r=|R|$,
$h=k-r$ and $V=U\setminus R$. Write $\mathcal B$ for
the family of its opposite sets and $d=|\mathcal B|$.

For $B\in\mathcal B$ let $l_i(B)$ count extensions of
color $i$ and put
$$
                 L_B=\prod_i l_i(B),\qquad
                 e_B=\sum_i (l_i(B)-1).
$$
Then $0\le e_B\le h$. In fact all $L_B$ choices of
representatives at $B$ give members of $J$, since one
choice does and single changes are effective exchanges.
Thus $B$ and all its colored extension points avoid $R$.
It follows at once that
$$
      \sum_{C\in J} p_C=\sum_{B\in\mathcal B}L_B,\qquad
      |M|\ge |J|+r d \quad(r\ge2),                            \tag{3}
$$
where $p_C$ denotes the product of exterior class sizes
and $M$ the full miss family. Indeed $B+y$ is missed
for every $y\in R$, giving $rd$ distinct sites using only
one point of $R$.

Use all the local components $(A,Z)$ with $A\supseteq R$
and $C_t\in J$ for $t\in Z$, writing $p(A,Z)$ for the
external product above. Then
$$
      \sum_{A,Z}|Z|p(A,Z)
              =\sum_{B\in\mathcal B}(h-e_B)L_B .              \tag{4}
$$
Each side counts states marked at a deletion $x\in C-R$
with $B+x$ missed. For a state at $B$ exactly $e_B$
choices give a colored extension, independently of the
representatives.

For $h\ge1$ write $\mathcal T_A$ for the union of the
external transversal families over the indicated components
at $A$. All the sites
$$
              V\setminus((A-R)\cup T),\qquad T\in\mathcal T_A
$$
are missed by (1). A single such site has complement of
size $h+2$ in $V$, allowing at most $\binom{h+2}3$ choices
of $T$ and then determining $A$. Hence for $r\ge2$
$$
             |M|\ge |J|+r d+
                      \frac{\sum_A|\mathcal T_A|}{\binom{h+2}3}.       \tag{5}
$$

### One varying point

If $h=1$ and $k\ge3$, the component is exactly one
local component at $R$. Put $n=|J|$. By (2) and (5)
$$
           |M|\ge n+p+\frac{k-1}2\left(\sum_t p_t+np\right).    \tag{6}
$$
For $k=5$ and at most 89 misses, write $a,b,c$ for the
numbers of members of types $421,331,322$ respectively,
the others having type $511$. The bound is
$$
             11n+6a+8b+14c+(2n+1)p\le89 .
$$
In particular at $n=8$ all types are $511$ and at $n=7$
at most one is larger. In the latter case (2) makes the
sum of products even as $p=0$, so the only possible
larger type is $421$.

### Two varying points

When $h=2$ the factors at $B$ have sizes $111,211,311$
or $221$ in decreasing order. Write $d_0,d_1,d_2,d_3$
for the respective counts. Then
$$
      d=\tfrac12\sum_{A,Z}|Z|p(A,Z)+d_2+d_3,\qquad
      \sum_{C\in J}p_C=d_0+2d_1+3d_2+4d_3 .
$$
Indeed $d_0+d_1$ is half the sum in (4).
At $k=5$ we have $|J|+3d\le89$ and $5|J|\le4d$,
so **at most 18 members** can occur. In this case $J$
has a graph representation on the nine points of $V$,
with edge set $\{C-R:C\in J\}$. A $B$ counted by $d_2$
gives a triangle of the graph on $V-B$, and one counted
by $d_3$ gives a four-cycle there. Indeed use the complements
in that five-set of all choices of representatives. Hence
in a graph with neither a triangle nor a four-cycle we
have $5|J|\le2d$, allowing at most ten members.

## Crossings at a face

If $A$ has extensions of all three colors, all active
extensions of $A$ lie in a single **complete** component
at this face. In fact any point $v$ with $A+v$ colored
has that color in every active exterior at $A$, by the
opposite palette of the corresponding split. Thus two
active extensions always have witnesses for both of the
other colors. This argument uses the exterior assumption,
without any condition on the exchanges.

For an arbitrary local component write $Q_i\subseteq S_i$
for the points giving $A+v$ of color $i$. A missed
$D=W\setminus T$ in (1) is active exactly when its
external representatives belong to the $Q_i$. Indeed for
$T$ of this form the three colored sites force activity.
Conversely, at active $D$, the colors at $T$ are forced
by the colored sites $B+v$ in the original state,
since each is a facet of $D+v$. Hence the cross labels
at $D$ give the three colors on $A+v$.

Thus the number of distinct active opposite sites reached
by deleting $t$ is exactly $\prod_i |Q_i|$ for every
$t\in Z$, and the same sites are reached at **all** those
members. Each such site has the whole set $Z$ among its
points. They belong to a single global component by
changing one representative at a time, with $A$ as
their common opposite set.

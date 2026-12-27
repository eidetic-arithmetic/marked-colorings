# Two fixed witnesses on opposite faces

Jason Gray and Nick Etz · Eidetic Arithmetic research draft (27 December 2026 UTC; attribution header added for public edition).

**Nick Etz and Jason Gray**
Mathematical investigation and drafting assisted by OpenAI models.

## The graph for one pair of points and labels

Partially color the $k$-sets of $U$, $|U|=2k+2$, with three
colors, different on disjoint sites. Write $M$ for the misses.
At a miss label each exterior pair by the color on the other
$k$ exterior points, blank at a miss. A rainbow triangle makes
a miss active.

Fix two points $u,v$ in a given order and two different colors
$j,l$. Write $i$ for the remaining color, $W=U-\{u,v\}$ and
$\bar X=W-X$. Use the following family and its upper shadow.
$$
 \begin{aligned}
 \mathcal G&=\{A\in\tbinom W{k-1}:c(A+u)=j,\ c(A+v)=l\},\\
 d(X)&=|\{A\in\mathcal G:A\subset X\}|,\qquad
 \mathcal H=\{X\in\tbinom Wk:d(X)>0\}.
 \end{aligned}
$$
On $\mathcal H\cap\overline{\mathcal H}$ join two $k$-sets
$X,Y$ if both $X\cap Y$ and $\bar X\cap\bar Y$ belong to
$\mathcal G$. This is a subgraph of the
Johnson graph, closed under complementation. The following
facts are **unconditional**.

* Each vertex $X$ has degree $d(X)d(\bar X)$, and each
  unordered disjoint pair in $\mathcal G$ gives exactly two
  edges, exchanged by complementation.
* A complementary pair of vertices is either two misses or
  **an active miss and a site of color $i$**.
* Along an edge $XY$ with $X,Y$ both of color $i$, the
  opposite active sites $\bar X,\bar Y$ have rainbow triangles
  witnessed at the same $(k-1)$-set, namely $X\cap Y$.
  Along an edge with $X,\bar Y$ of color $i$, there is a
  crossing. The common points $u,v$ give the first two colors
  on extensions of both faces, and the two sites of color $i$
  add the **same** point on the two sides.

Indeed write $A=X\cap Y$, $B=\bar X\cap\bar Y$. Choosing
$A\subset X$, $B\subset\bar X$ from $\mathcal G$ gives
$X=A+x$, $\bar X=B+y$, and $Y=A+y$, $\bar Y=B+x$. All four
sets are vertices. This proves the count. Every colored $X$
avoids both colors at $B$, so has color $i$ and forces
$\bar X$ missed with a rainbow triangle witnessed by
$A+u,A+v,A+x$. This proves all the assertions.

## Charging each omitted pair at most once per missed endpoint

Sum over unordered point pairs in a fixed order and over all
six orders of two different colors. Use $\mathcal H$ for the
shadow corresponding to each summand. Then
$$
 \boxed{\displaystyle
 \sum_{u<v}\sum_{j\ne l}\frac12
          |\mathcal H\cap\overline{\mathcal H}|
       \ \le\ \binom{k+2}2 |M| .}                                \tag{1}
$$
Indeed for fixed $X,\bar X$ the common first colors of all
qualifying orders and the common second colors occupy disjoint
sets of colors. More explicitly let
$$
 P_u(X)=\{c(A+u): A\subset X,\ |A|=k-1,\ A+u\text{ colored}\}
$$
and define $P_v(X)$ analogously. The first entries of the
qualifying orders belong to $P_u(X)\cap P_u(\bar X)$ and the
second to $P_v(X)\cap P_v(\bar X)$. These intersections are
disjoint by proper coloring, since $A+u$ and $B+v$ are
disjoint when $A\subset X,B\subset\bar X$. Thus there are at
most two orders. If there are two, all three colors occur
in each union $P_u(X)\cup P_v(X)$ and
$P_u(\bar X)\cup P_v(\bar X)$. Both sites are missed. This
proves the bound at each complementary pair separately, giving
(1) because each miss has $\binom{k+2}2$ exterior pairs.

There is a matching interpretation for each term. Group
simultaneous exchanges with the same omitted pair $uv$
before charging a disagreement. Conditional on retention of
$X$ with this omission, the matching pairs $X$ bijectively
to $\bar X$. Thus the expected number of neighbors of $X$
in this graph reached by a matched exchange is
$d(X)d(\bar X)/k$. Every such exchange has its two witnesses
present at **both** of the faces $A,B$. This description
keeps the case of two misses at an omitted pair, even if they
are both inactive.

## The exact graph under the exterior hypothesis

Now assume at each active miss that every exterior point sees
two labels, and that points missing different labels have a
labeled pair. Write $a_C$ for the missing labels at an active
$C$, its exterior colors. There are no exchange assumptions.
Whenever $C+t$ has a colored facet it must have color $a_C(t)$,
as it is disjoint from all sites giving labels incident to $t$.

In each graph the two-miss pairs are now pairs of **inactive**
misses. Indeed $A+u,A+v$ force the two distinct exterior
colors at $X=A+x$ if $X$ is active. Then $\bar X$ has the
third color by the exterior hypothesis. This works at either
endpoint.

For an active $X$ and two exterior points of colors $j,l$,
the degree factor on the other side is exact.
$$
                d(\bar X)=|a_X^{-1}(i)|.                         \tag{2}
$$
In fact $\bar X-y$ belongs to $\mathcal G$ precisely when
$a_X(y)=i$. The forward implication uses the rainbow
triangle on $u,v,y$ since $\bar X$ has color $i$. The reverse
uses the two cross pairs involving $y$. On the original side,
$d(X)$ counts the deletions $x$ at which **both**
substitutions of $u,v$ survive.

For example let $E$ be the sum of the numbers of unordered
disjoint pairs in all the families $\mathcal G$ in (1).
At each active site $C$ put
$$
 s_i(C)=|a_C^{-1}(i)|,
 \qquad n_i(C,x)=|\{t:c(C-x+t)=i,\ t\notin C\}|.
$$
In the second sum below use each complementary vertex pair
of inactive misses in each graph once. Then
$$
  2E=
   \sum_{C\text{ active}}\sum_{x\in C}\sum_{i=1}^3
                  s_i(C)n_j(C,x)n_l(C,x)
     + \sum_{\{X,\bar X\}\text{ inactive}}d(X)d(\bar X),         \tag{3}
$$
where $j,l$ are the two other colors for each $i$.
Indeed each graph edge is paired with its complement,
and summing degrees at one endpoint of each complementary
vertex pair gives the number of edges. Use (2) at active
endpoints and sum over the pairs of surviving substitutions.
The ordered point convention counts each such pair once.

## A family forced by one inactive extension

Fix a $(k-1)$-set $B$ with $B+z$ active and $B+x$ inactive.
Let $i=a_{B+z}(x)$. For any $t_j,t_l$ giving the two other
colors on $B+t_j,B+t_l$, the site
$$
                 D=U-(B\cup\{x,t_j,t_l\})
$$
is **inactive**. In particular if $B$ has extension
multiplicities $n_1,n_2,n_3$, this forces $n_jn_l$
distinct inactive misses disjoint from $B+x$.
This generalizes the [single missing representative
argument](Partial-Lists.md#a-rainbow-four-set-with-both-kinds-of-missed-extension).
No color at a third extension of $B$ is required.

To prove it use the graph with $u=t_j,v=t_l$. At $B+z$
the three points $x,u,v$ have colors $i,j,l$.
The cross pairs $x,v$ and $x,u$ show that
$D-z\in\mathcal G$. Since also $B\in\mathcal G$, the sites
$D,B+x$ are complementary vertices. Inactivity at one
endpoint thus forces it at both.

When $B$ has all three colors on its extensions, $i$ does
not depend on the choice of active $B+z$. Indeed all such
extensions are joined by effective exchanges, using the two
nonexchange colors among the colored points. The
[link theorem](Effective-Links.md#a-list-theorem-without-a-swap-condition)
then fixes the color on every inactive point $x$.

## Simultaneous test at every opposite face

Here is the resulting use in component searches. At any
active $C$ take representatives $t_i$ of the three colors,
$B=U-(C\cup\{t_1,t_2,t_3\})$. Write $A=C-x$, $x\in C$.
The [crossing equivalence](Effective-Links.md#crossings-at-a-face)
applies with all representatives and all component sizes.
$$
            B+x\text{ active}
      \quad\Longleftrightarrow\quad
            A+t_i\text{ colored for every }i.                    \tag{4}
$$
The reverse direction uses the rainbow at $A$. For the forward
direction the colors on $B+t_i$ force the exterior colors at
$B+x$, and their cross pairs give all three required sites.

In particular, the conjunctions on the right are identical
as truth values across **all states using $B$ and avoiding
$x$ among their representatives**. If $B$ has an active
extension, an inactive $B+x$ forces the **same index $i$**
to give an inactive $A+t_i$ in every such state, by the
preceding section. With no active extension of $B$ the
index need not be selected uniformly by this proof.

For $k=5$ and a component in which only $r$ is common to
all members, take $x=r$. Every $B+r$ is missed, since a
positive color would give an effective exchange removing
$r$. Write $e=C-r$ and regard the component and its
opposite sets as two families of four-sets on the other
eleven points. The vertices $B$ with $B+r$ active are
therefore recovered from the colored extensions of the
$e$ by (4), and every $B+r$ with incompatible conjunctions
is excluded. The graph and (4) also apply for a separate
choice of $x$ in each state when there is no common point.
These tests do not assume that the opposite active members
belong to the original component.

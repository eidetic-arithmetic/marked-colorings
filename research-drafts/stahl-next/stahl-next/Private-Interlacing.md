# Interlacing when the misses have private faces

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The theorem in every rank

Let $r\ge1$. On $2r+4$ points color some $(r+1)$-sets with three
colors, with different colors on disjoint sets. Call an uncolored
site a miss. Suppose every miss $C$ has a **private face**, an
$r$-set $A\subset C$ for which $C$ is the only missed extension.
Choose one such $A$ per miss, writing $C=A+x$.

Call $A$ rainbow if its other $r+3$ extensions show all three
colors. Choose $t_i$ with $A+t_i$ of color $i$ for $i=1,2,3$.
The complement $D$ of $A\cup\{t_1,t_2,t_3\}$ must be missed.
It contains $x$, and the chosen private face of $D$ is $B=D-x$.
Indeed if it is $D-y$, all $(D-y)+t_i$ are colored and comparison
with the other two witnesses forces color $i$. Hence $A+y$ is
missed, giving $y=x$. Thus $B$ is rainbow, and the same choices
give the reverse transition. Join $A,B$ in a graph. The spare
point $x$ is constant within each component.

**An odd number of components have the following property.** In
every order of the ground off their spare, an odd number of
their edges interlace. This remains true if any fixed selection
of points switches signs. That is, give the points of $A$ sign
$+$ and of $B$ sign $-$, make the switches, then ask whether
the resulting signs on $A\cup B$ alternate. In particular a
rainbow private face exists, without requiring a common spare.
In every order without switches each of these components has
an odd cycle made entirely of interlacing edges.

At $r=4$ the [product theorem](Rainbow-Fans.md#a-condition-on-the-missed-five-sets)
therefore gives at least 90 misses whenever the private-face
hypothesis holds and, in each rainbow component, each color
count varies by at most one. It is enough to check this variation
in one of the components of odd parity.

For a full coloring off a common spare the original interlacing
parity follows from the [general rainbow-pair theorem](rainbow-pairs.md#general-hypotheses).
Here two disjoint misses may occur. The extra step is filling
a square at such a pair using both private faces simultaneously.

## Parity within one component

For fixed $B$ and $A_0$ of size $r-1$ disjoint from $B$ and off
the spare, there are zero or two completions $A_0+u$ adjacent
to $B$. The four points outside $B,A_0$ and the spare must lose
one point to leave all three colors on extensions of $B$.
This requires multiplicities $2,1,1$ and gives the two choices
in the repeated color. Reversibility places both in the component.

Thus the sum of the two oriented signed faces $(A,B),(B,A)$
over the edges is invariant under sign reversal $\tau$ and has
zero boundary over $\mathbb F_2$. In particular interlacing
parity is independent of order and switches. To verify this,
write $u_j$ for the indicator that a signed face of size $j$
alternates starting positive in the chosen order after the
switches. Let $\delta$ sum a function over one-entry deletions.
The [word identity](rainbow-pairs.md#signed-faces-and-alternating-words)
gives
$$
                \delta u_{j-1}=(1+\tau)u_j \qquad (j\ge2).
$$
For any two choices the difference $v_j$ of their indicators
has the form $\delta w_{j-1}+(1+\tau)w_j$ with $w_0=0$.
Indeed $v_1$ is invariant and any invariant function on nonempty
signed faces is $(1+\tau)w$ by choosing one of each opposite
pair. Inductively $v_j+\delta w_{j-1}$ is invariant by the word
identity and $\delta^2=0$. Summing $v_{2r}$ over the oriented
faces gives zero. Each interlacing edge contributes exactly one
orientation to the sum of $u_{2r}$.

With no switches the interlacing subgraph has even degrees.
At $A$ the other side must choose one point in each circular
gap between successive points of $A$. For any such choice $B$,
the indicator that the three remaining points have all three
colors at $A$ equals, modulo two, the number of pairs of them
with colors 1 and 2. For each fixed such pair outside $A$ the
number of gap choices avoiding the pair is even. Indeed the
$r$ gap sizes after exclusion sum to $r+1$, so at least one
is even. Hence an odd number of interlacing edges entails an
odd cycle.

## Chains on three colors

We prove the total parity using the
[signed cells](rainbow-pairs.md#images-of-the-dual-cells)
on all $n=2r+4$ points. A face is a disjoint pair $(X,Y)$ with
positive side $X$ and negative side $Y$. Its dual dimension
is $d=n-|X|-|Y|$. Write $F(X,Y)$ for a $d$-chain on the
boundary of the octahedron with vertices $\pm1,\pm2,\pm3$.
An opposite pair of vertices is forbidden in a simplex.
Coefficients throughout are modulo two. Use only $0\le d\le2$.

A face is regular if one side contains a colored site. Every
$(r+2)$-set contains one, since even if it contains a miss,
extending that miss's private face by the extra point works.
Fix a representative color on each set containing a colored
site, from such a site. At every regular face take the signed
representative on the larger side containing a colored site,
breaking ties compatibly with reversal. Thus comparable faces
cannot have opposite labels, by disjointness.

For a regular face take $F$ to be the sum of the image simplices
of all flags from this face through successive one-point
enlargements to a full face, omitting degenerate simplices.
Equivalently, this is the simplicial image of the subdivided
dual cell. Then
$$
           \partial F(X,Y)=\sum_{\rho\gtrdot(X,Y)}F(\rho)
                    \qquad (d=1,2),                            \tag{1}
$$
where the sum is over immediate enlargements. Indeed interior
flag faces cancel in pairs. This also gives zero for the sum
on the right at every regular face of dual dimension three,
since the target has dimension two.

## The square at two disjoint misses

The only nonregular faces in dimensions zero through two are
pairs $(C,D)$ of disjoint misses, of dimension two. Write
$C=A+x,D=B+y$ using the chosen private faces, and $i,j$ for
the two remaining points. Put
$$
 a_t=c(A+t),\qquad b_t=c(B+t)
$$
on their respective colored extensions. For $t=i,j$ put
$a'_t=c(C+t)$ and $b'_t=c(D+t)$, using the representatives
on these larger sets. Set $h=c(C+i+j),\ g=c(D+i+j)$.

The boundary to be filled is the sum of the four regular edge
chains. After dropping repeats it follows the loop
$$
              +a'_i,\ +h,\ +a'_j,\ -b'_i,\ -g,\ -b'_j,\ +a'_i.
$$
Indeed at a tie $(C+j,D+i)$ the label is one of its two
representatives, so the two steps there give just the edge
between those representatives. Likewise at the other tie.

For the positive part include a chain in the all-positive
triangle with boundary the loop
$$
            a'_i,\ h,\ a'_j,\ a_j,\ a_i,\ a'_i.                \tag{2}
$$
Such a chain exists and is unique, either zero or the triangle,
since the loop is a cycle in the three-edge graph. Include its
negative-side counterpart too. At each of the two mixed edges
join the old to the new choices by triangulating the quadrilateral,
for example
$$
              +a'_j,\ -b'_i,\ -b_i,\ +a_j,\ +a'_j.
$$
Every positive choice here is compatible with every negative
choice since $C+j$ and $D+i$ are disjoint. These triangles are
mixed whenever nondegenerate.

It remains to fill
$$
                   +a_i,\ +a_j,\ -b_i,\ -b_j,\ +a_i.
$$
This too uses only mixed triangles. Indeed the colors $a_y,b_x$
are distinct by disjointness, and
$a_i,a_j$ avoid $b_x$ while $b_i,b_j$ avoid $a_y$. Thus the two
pairs of colors share at most one color. If $a_i=b_i$ and
$a_j=b_j$, the loop already cancels. Otherwise use a diagonal
with distinct underlying colors. These fillings give (1)
and can be chosen compatibly with reversal.

## The resulting obstruction at a miss

Consider a nonregular face $(C,B)$ of dual dimension three,
with $C=A+x$ a miss, $|B|=r$, and remaining triple $T$.
If a side were larger than $r+1$ it would contain a colored
site, so this and the reversed case exhaust the possibilities.
The sum $Z$ of the six immediate chains in (1) is a 2-cycle
by cancellation. Thus it is zero or the whole octahedral cycle.

We claim that $Z$ is the whole cycle precisely when the three
$a_t=c(A+t)$ for $t\in T$ are distinct. It suffices to compute
the boundary of just the all-positive part of $Z$.

* For the neighbors $(C+i,B)$, an all-positive nondegenerate
  flag must add two more points to the positive side. Adding to
  the negative side would either repeat the positive label
  or give a negative label. Hence these flags give the positive
  triangles with vertices
  $a'_i,h_{ij}=c(C+i+j),c(C\cup T)$, for all ordered pairs
  $i,j\in T$ with $i\ne j$. In their boundary the edges through
  the last vertex cancel in pairs, leaving the paths
  $a'_i,h_{ij},a'_j$ for each unordered pair $i,j$.
* For the opposite neighbor $(C,D)$ with
  $D=B+(T\setminus\{i,j\})$, the positive contribution has
  boundary (2) with $h=h_{ij}$. This applies even when $D$
  is colored. In that case no flag starting at $(C,D)$
  is all positive, and all entries of (2) avoid the color
  of $D$, so its edges cancel.

Adding the boundaries therefore leaves just the triangle walk
through the three $a_t$, since each connector $a'_i,a_i$ occurs
twice. This is nonzero exactly as claimed.

## Counting the essential components

Let $x_d$ sum the chains $F$ at faces of size $n-d$
alternating from positive in an arbitrary fixed order on the
points, for $0\le d\le2$. By the word identity and (1),
$$
             \partial x_d=(1+\tau)x_{d-1}\qquad (d=1,2).
$$
The alternating count from either sign on the colors is odd
in each $x_d$. Indeed $x_0$ is one vertex, and the same word
identity on colors preserves the count at each step. Thus
$(1+\tau)x_2$ contains the alternating facet. It is a cycle
since $(1+\tau)^2=0$, so it also contains the all-positive facet.
By the word identity on points it is the sum, over alternating
faces of size $2r+1$ starting positive, of the chains $Z$
just computed, with zero contribution at regular faces.

Consequently an odd number of oriented transitions have
$A+x,B$ alternating starting positive, with $A+x$ positive.
For each component, delete its spare $x$ from the order and
switch the signs of all points preceding it. The count in
that component is exactly the count of interlacing edges after
these switches. Indeed deleting $x$ leaves alternation with
the prefix switched, up to sign. Conversely an interlacing edge
after switches uses an even number of points preceding $x$.
If that number were odd, undoing the switches would unbalance
the two equal side sizes. Thus $x$ can be inserted at an odd
position with positive sign in exactly one orientation of the
edge. By componentwise invariance this proves the theorem.

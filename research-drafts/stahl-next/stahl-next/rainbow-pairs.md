# Alternating pairs from local bounds on colors

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## Theorem

Color the five-sets of $m\ge12$ points, giving disjoint sets different
names. Put $p=m-8$. Suppose **every $m-3$ points see at most $p$
names**. Call an ordered pair of disjoint four-sets $(A,B)$ rainbow if
$$
            f(A+i)=f(B+i)\quad(i\notin A\cup B)
$$
and these $p$ names are distinct.

1. In every linear order of the points, **an odd number of unordered
   rainbow pairs interlace**. That is, on the eight points of the
   pair, membership alternates between the two sides.
2. **Some rainbow pair can reach its reversal** by changing one
   point on one side at a time, always keeping a rainbow pair
   with the same $p$ names.

There is no separate bound on the total number of names. For
comparison, Chen's alternative Kneser coloring lemma gives a
colorful $K_{p,p}$ minus a perfect matching for a coloring using
$p$ names globally. See [Alishahi, Hajiabolhassan and Meunier,
Corollary 1](https://arxiv.org/pdf/1606.02544#page=2) and the
discussion just after it. The global optimality hypothesis is
missing here. The proof below localizes the parity calculation
using signed faces and their links.

## General hypotheses

Let $k=r+1\ge2$, $m\ge2k$, $p=m-2r$, and now take $r$-sets
as sides and color $k$-sets. Denote by $P(A)$ the names used on
$k$-sets in the complement of $A$. Both conclusions hold if
$$
\begin{split}
 |P(A)|&\le p && (|A|=r-1),\\
 |P(A)|&<m-2|A| && (0\le |A|<r-1).
\end{split}
$$
For $r=4$ these follow from [palette growth](palette-growth.md#theorem).
The conditions apply in particular to any optimal ordinary Kneser
coloring in any rank.

## Completing a partial pair

Fix disjoint $A_0,B$ of sizes $r-1,r$. If $(A_0+x,B)$ is rainbow
with names $C$, the $p$ distinct names on the $B+i$ outside this
pair exhaust $P(A_0)$. Hence $f(B+x)=f(B+y)$ for exactly one such
$i=y$. The only possible other rainbow completion is $(A_0+y,B)$,
and it works. The name on $A_0+x+y$ is already right. For an
outside $z$ different from $x,y$, the name on $A_0+y+z$ belongs to
$P(B)=C$. Comparing with all $B+i$ disjoint from it, including
$B+x$, forces $f(B+z)$. Thus the number of completions is zero or
two, and both use the same names. This also works with sides exchanged.

## Signed faces and alternating words

Work over $\mathbb F_2$. The signed complex on a finite ground
has two vertices $+i,-i$ per point. A face is a pair $(A,B)$ of
disjoint sets, with $A$ positive and $B$ negative. Write $\tau$ for
sign reversal. On $d$ points this is the boundary of the
$d$-dimensional cross-polytope. Its top cycle is the sum of all
$2^d$ facets.

Fix an ordering. Let $u_j$ indicate faces of size $j$ whose signs
in increasing order alternate starting positive. On every face
of size $j+1$, $j\ge1$, we have
$$
          \sum_{\text{delete one vertex}} u_j
                 = u_{j+1}+u_{j+1}\circ\tau .
$$
Indeed an alternating word allows one suitable end deletion.
A word with one equal consecutive pair allows both deletions there
or neither. With more repetitions no deletion works.

We will use signed complexes on both points and names. On the
points give each nonempty face $\sigma=(A,B)$ a dual cell of
dimension $d=m-|A|-|B|$. Its boundary is the sum of the dual
cells of its immediate enlargements. Concretely its subdivision
consists of increasing chains of faces starting at or above
$\sigma$. The chains strictly above it subdivide the signed
complex on the $d$ unused points, its boundary. We use just this
boundary rule and the fact that each two-step enlargement is
counted twice.

## Images of the dual cells

Assign each such cell a $d$-chain $F_\sigma$ in the signed complex
on the names. Require sign reversal to commute with this assignment.
The allowed subcomplex $K_\sigma$ permits positive names from $P(B)$
and negative names from $P(A)$, still forbidding opposite signs
of one name. It shrinks under enlargement of $\sigma$.

If $P(A)\ne P(B)$ this complex is a cone, with apex a name
available in just one sign. For equal palettes it is the signed
complex on their common names.

Call $\sigma$ small if both sizes are at most $r$.
On the nonsmall faces choose a signed name of a $k$-set in one of
the two sides with its corresponding sign, choosing oppositely on
opposite faces. This labels the vertices of the subdivision of each
nonsmall dual cell. A chain has no conflicting labels since
opposite signs come from disjoint sets. Send the subdivided cell
to its simplicial image chain, dropping degenerate simplices.
These chains are in $K_\sigma$, and
$$
         \partial F_\sigma=\sum_{\rho\gtrdot\sigma} F_\rho
$$
where the sum is over immediate enlargements.

For small faces work in decreasing order of size, writing $z_\sigma$
for the sum on the right. We get the same equation except that for
a rainbow pair we have
$$
     \partial F_\sigma=z_\sigma+D_\sigma,
$$
where $D_\sigma$ is the top cycle on the $p$ names of that pair.
Write $D_\sigma=0$ elsewhere.

### Both sides full

When both sizes are $r$, $d=p$, and $z_\sigma$ is the image of
the subdivided boundary. In the cone case fill it by coning.
Otherwise the common palette has size at most $p$. For size less
than $p$ the chain is zero by dimension.

For common palette $C$ of size $p$, the map on the boundary has
the same degree modulo two as the simplicial map on the unused
points
$$
             +i\longmapsto +f(A+i),\qquad
             -i\longmapsto -f(B+i).
$$
Indeed on the subdivision choose any vertex of each face of
unused signed points and apply this displayed map. The vertex
selection is homotopic to the subdivision identification by
straight lines within faces. The two maps to the names are also
homotopic by straight lines. On any chain, all labels of either
map in either sign come from sets within the corresponding side
of the largest face, so their union is a face.

The all-positive facet on $C$ has one preimage facet if the
$f(A+i)$ are distinct, and zero otherwise. In the distinct case
$f(B+i)$ has to equal $f(A+i)$ by comparison with all other
$A+j$. Thus $z_\sigma$ is exactly $D_\sigma$, since the only
nonzero top cycle is the full one. Take $F_\sigma=0$ in this case
of equal palettes.

### Smaller faces

The chain $z_\sigma$ is a cycle. In taking its boundary all
two-step enlargements cancel. The possible extra terms from
rainbow pairs cancel by the [two completions](#completing-a-partial-pair)
with identical sets of names. For unequal palettes we can again
cone. For equal palettes their size is strictly less than $d$.
Indeed use the bound on the larger side, using $p<d$ if that side
has size $r$ or $r-1$. Thus $z_\sigma=0$ by dimension. All fillings
can be chosen in opposite pairs, since $\sigma$ is nonempty.

## Counting interlacing pairs

Let $x_d$ be the sum of $F_\sigma$ over the faces of size $m-d$
alternating from positive. By the word identity and the boundary rule,
$$
  \partial x_d=(1+\tau)x_{d-1}+E_d \qquad(1\le d\le m-1),
$$
where only $E_p$ can be nonzero. It is the sum of the top cycles
$D_\sigma$ from interlacing rainbow pairs, one orientation per
unordered pair. The chain $x_0$ is a single vertex. Also $x_{m-1}=0$,
since there are fewer than $m$ names.

On the names, in any order, count the alternating facets of $x_d$
starting with **either** sign, with coefficients modulo two. This
count starts at one and ends at zero. By applying $u_d$ to the
displayed boundary equation, the change at each step is $u_d(E_d)$.
Each top cycle on $p$ names contains exactly one facet counted by
$u_p$. The total change gives the claimed odd number of pairs.

Finally form the graph of ordered rainbow pairs under the single
exchanges above. If no component reaches its reverse, take one
component from each pair of opposite components. Its faces summed
over all chosen components form a cycle in the signed complex on
the points, by the two-completion rule. The number of interlacing
faces in this cycle is even by the word identity with $j=2r-1$.
But each unordered interlacing pair is counted exactly once.
This contradiction proves the path assertion.

## Consequence for three marks

Let three designated points carry nonnegative integer weights
$w_i$ of total $W$. Let $U$ be the other $m\ge12$ points.
If $p+2+W$ names supply demand $1+e(S)$ on five-sets with disjoint
palettes on disjoint sets, choose one name at each ordinary site.
Then **some $m-3$ ordinary points see $p+1$ chosen names**.
This count is exact, since every $m-2$ ordinary points see at most
$p+1$ by the demand on their complement.

Otherwise take the path from the theorem, with fixed names $C$.
At either side $A$ of each pair let $P_i(A)$ be the palette of
$A+i$ for marked point $i$. It avoids $C$ because the complement
of $A$ sees $C$. For a triple $T$ of the opposite side let $K_i(T)$
be the complement in all names of the palette on $T$ extended by
the other two marks. Then
$$
     P_i(A)\subseteq K_i(T)\setminus C,\qquad
     |P_i(A)|\ge 1+w_i,\qquad |K_i(T)|\le p+1+w_i .
$$
As $C\subseteq K_i(T)$, equality holds in the inclusion.
During an exchange of $A$ we can keep $T$ fixed. Consequently
all three palettes on the first side agree with their respective
values on the final first side. These two sides are disjoint.
Extending them by different marks forces the three palettes to be
pairwise disjoint. They need $W+3$ names outside $C$ and have
only $W+2$.

For $m=11$ the [eleven-point chain theorem](chain-eleven.md#consequence-for-three-marks-at-fourteen)
gives the same consequence. The next case to study has $m-3$
ordinary points already seeing $p+1$ names, with no extra name
available upon adding any single ordinary point.

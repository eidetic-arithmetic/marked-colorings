# A different witness for each disjoint pair

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## The result

Partially color the five-sets of twelve points with three colors,
different on disjoint sets. Assume every six-set contains a colored
site and every active miss has a four-face in no other miss.
As in the [square calculation](Cone-Squares.md#the-bounds), at
a miss $C$ label a pair of the seven exterior points by the color
on the other five exterior points, leaving the pair blank at a
miss. Activity means there is a rainbow triangle of labeled pairs.

**There are at least 90 misses if every inactive miss either has
a point in all its disjoint misses or has at most four disjoint
misses.** The alternatives may vary independently from miss to
miss. In particular a counterexample needs an inactive miss with
at least five disjoint misses and no such common point.

Here is a more general sufficient condition replacing both
alternatives. At each inactive miss call a point a witness of a
set of exterior points if it is outside the set and joined to
every point in the set by a labeled pair. Require all the following.

1. For each blank pair, its witnesses are nonempty and connected
   by labeled pairs within the witness set.
2. Each triple containing at least two blank pairs has a witness.
3. Two disjoint blank pairs with at least one blank cross pair
   have a witness of their union.

These conditions also work with up to five blank pairs whenever
the connectivity requirement holds. In fact a point in all
disjoint misses is incident only to labeled pairs, so it gives
all the requirements at once. With at most five blanks there is
a witness of any blank pair, since its other five points cannot
all be blocked. The triple in the second requirement leaves four
points with at most three remaining blanks. The four points of
the third requirement leave three points with at most two
remaining blanks. Finally with at most four blanks the witnesses
of a blank pair are connected. For $s$ witnesses, at least
$1+(5-s)$ blanks have already been used outside the witness
set, leaving at most $s-2$ within it. Disconnecting $s$ points
requires at least $s-1$ blanks.

## Local charges

Suppose there are fewer than 90 misses. Keep the representatives
on six-sets, the bits $h_C$ and the private active components of
[the square calculation](Cone-Squares.md#the-charge-at-one-end-of-a-square).
These use no common point assumption. At an inactive $C$, write
$a_i$ for the representative color at $C+i$. The bit
$h_C(i,j,k)$ indicates that $a_i,a_j,a_k$ are distinct. It
vanishes on fully labeled triangles, and its sum on the four
triples of a four-set is zero.

At a blank pair $ij$ corresponding to the opposite miss $D$ put
$$
                    u_{C,D}=h_C(i,j,p)
$$
for any witness $p$ of $ij$. This is independent of the choice.
For witnesses $p,p'$ joined by a labeled pair apply the four-triple
identity to $i,j,p,p'$. The two triangles through $pp'$ are fully
labeled. Now use connectivity. Take zero at labeled pairs and
take all charges zero on the active side, as before.

At each inactive miss the sum of the three edge charges on
a triple equals $h_C$ on that triple. For zero or one blank
this follows directly, using the third point as witness when
there is one blank. Otherwise take a common witness by the
second requirement and use the four-triple identity.

Thus the [two global identities](Cone-Squares.md#the-two-global-identities)
hold for $R_{C,D}=\chi_{C,D}+u_{C,D}+u_{D,C}$ as there.
The passage from the square fillings to these identities uses
only the triple equation at inactive misses, zero charges at
active misses, and the even parity of the private components
under the assumed bound on the total number of misses.

## One color at all witnesses of edges of the graph

The [color test](Cone-Squares.md#a-color-test-for-an-edge)
works with any chosen witnesses $p,q$ of the unused pair $ij$
at $C,D$ respectively. Indeed it only requires that
$D-p+i,D-p+j,C-q+i,C-q+j$ are colored, and that the charges
are computed at $p,q$. The exclusion of edges incident to active
misses likewise only uses a witness at the inactive end.
Consequently every edge joins inactive misses, and the last
condition of [the graph obstruction](Cone-Spectrum.md#an-obstruction-for-a-graph-of-disjoint-pairs)
holds, using $r=p$ at $D$.

Fix $C$ and use $G_C$ for the graph of unused pairs from its
edges of $R$. At $ij\in G_C$ the color test gives
$$
  z=a_p=c(D+q),\qquad
  c(C-q+i)=c(D-p+i),\qquad c(C-q+j)=c(D-p+j),
$$
with the latter two colors distinct and different from $z$.
Here $c(D+q)$ denotes its representative. In particular **every
colored site of $C+p$ has color $z$**, since it must avoid the
two colors of $D-p+i,D-p+j$. This holds with the same $z$ for
all witnesses $p$ of $ij$, keeping $q$ fixed.

Any two edges of $G_C$ have a common witness. For incident
edges use the second requirement. For disjoint edges use the
third, unless every cross pair is labeled. In that exception
both endpoints of the second edge would be witnesses of the
first. Their six-sets through $C$ would both be monochromatic
in the same color, contradicting the two distinct colors
required at the second edge.

It follows that the witness color $z$ is the same for all
edges of $G_C$. At each incident point $i$ there is exactly
one color other than $z$ on the colored sites of $C+i$.
Existence follows from $C-q+i$. The other color is excluded by
$D-p+j$, disjoint from $C+i$. The unique colors at $i,j$ differ,
so they give a bipartition of $G_C$. Also a witness of any edge
is isolated in $G_C$ because its six-set is monochromatic in
$z$. The empty graph already has the claimed structure.

The graph obstruction now gives at least 91 inactive misses,
a contradiction. This proves the result.

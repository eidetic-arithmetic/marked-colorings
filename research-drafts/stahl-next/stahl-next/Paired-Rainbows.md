# When every exterior color occurs twice

**Jason Gray and Nick Etz — Eidetic Arithmetic research programme**

## A product theorem in arbitrary dimension

Let $c\ge2$. On $3c$ points take a nonempty connected family
$\mathcal R$ of $c$-sets. Suppose all their $(c+1)$-set
extensions are colored consistently with $c$ colors, with
different colors on disjoint sites. At each $A\in\mathcal R$
suppose **every color occurs twice** on its extensions, giving
pairs $P_i(A)$ of exterior points. Require the reversible rule.
Each transversal $T$ gives
$$
             B=U\setminus(A\cup T)\in\mathcal R,
$$
with the colors on $T$ unchanged at $B$. Connectedness is
under these transitions. Such a component occurs, for example,
in an optimal Kneser coloring if every exterior part in that
component has at least two points.

**The colors have a fixed matching, with unmatched colors
allowed. Each single color has a block of three points, each
matched pair a block of six. The family is exactly the product
taking one point from every triple and two from every six-set.**
In particular with $h$ matched pairs the count is
$$
                            3^{c-2h}15^h.
$$
The exterior labels in each block depend only on the selected
part of that block. In a six-set they arise from a coloring
of its triples in the two colors, opposite on complementary
triples and with each pair in exactly two triples of either
color. No interlacing hypothesis is needed.

## Transpositions on a triangle

Every transition $A,B$ gives a triangle $A,B,C$ partitioning
the ground. Indeed $C=T$ is the complementary transversal
to $B$ at $A$, and $A$ itself is a transversal at $B$ since
$C$ took one point of each color. Thus the three sets belong
to the family and each point has the same color at the other
two sets. Write $a_i,b_i,c_i$ for their respective points of
color $i$.

At $A$ interchange $b_i,c_i$ between the other two sides.
This gives another triangle. The colors on $B\cup C$ are
unchanged. On $A$ the permutation of colors is either the
identity or a transposition $(i\,j)$. In fact at
$B'=B-b_i+c_i$, the point $a_i$ can take any color, but
$a_j$ for $j\ne i$ can take only $j$ or $i$. For any other
color $k$, take a transition from $B$ choosing $c_i,a_j$ and
representatives of the other colors. The opposite witness of
color $k$ is disjoint from $B'+a_j$. The permutation assertion
now follows since every color is used once on $A$.

**If interchanging color $i$ at $A$ induces $(i\,j)$,
then interchanging $j$ at $B$ induces the same transposition.**
Indeed take $B'$ as above and $A'=A-a_j+c_j$. These are
disjoint. The site $B'+a_j$ has color $i$ and is disjoint
from $A'+b_i$, so $b_i$ must change color at $A'$. The only
possible nontrivial permutation is then $(i\,j)$.

We can use either of the other two sides in place of $B$.
Iterating the implication, the transposition $(i\,j)$ occurs
at **all three sides in both directions** $i,j$. For example
to go from direction $i$ at $A$ to direction $j$ at $A$,
go around the triangle in three steps. Thus each triangle
defines a matching of colors, specifying all its transpositions.

## The matching is independent of the triangle

Fix a side $A$. Its triangles can be traversed by independent
interchanges in each direction between the other two sides.
Suppose $i,j$ are matched in one triangle. Moving in direction
$i$ or $j$ preserves their match by reversal. For a move in
a third direction $k$, compare the paths of directions $k,i$
and $i,k$. They end at exactly the same triangle and induce
the same permutation on the labels of $A$.

If the first $k$ move fixes the labels, the subsequent $i$
move must induce $(i\,j)$. Indeed the other path starts with
$(i\,j)$ and a nontrivial $k$ move after it would give a
product of two distinct transpositions, neither identity
nor a single transposition. If the first $k$ move induces
$(k\,l)$ then $i,j,k,l$ are distinct. Writing $X,Y$ for
the last permutations on the two paths, we have
$$
                   X(k\,l)=Y(i\,j),
       \qquad       Y^{-1}X=(i\,j)(k\,l).
$$
The only factorization of two disjoint transpositions into
two transpositions uses these very factors. Since $X$ must
involve $i$, it is $(i\,j)$ again. Reversal rules out any
new match. Thus the entire matching persists.

All triangles at one side are connected by these moves,
and the transition graph is connected. This proves constancy
throughout. In any move the labels stay within their own
singletons or matched pairs. Consequently the associated
blocks of points are fixed too.

## Filling the layers

For a triangle $A,B,C$ and any $a_i\in A$, the exchange
$A-a_i+c_i$ is available by a transition and return via $B$.
Given any desired replacement from outside $A$ in the same
block as an interior point $a$, choose the triangle so the
replacement is $c_i$. In a singleton block $a=a_i$ already.
In a paired block, if necessary interchange $b_j,c_j$ in the
partner direction $j$ at $A$. This makes $a$ the point of
color $i$ while preserving $c_i$. Thus every exchange in
each block is available. This proves the product assertion.

During these exchanges the exterior colors in all other
blocks are unchanged, by the triangle rule. Hence each block
has well-defined labels independent of the other choices.
In a six-set every triple is a labeled extension of a selected
pair, and its color does not depend on the pair used by
consistency. Complementary triples have different colors by
choosing disjoint selections in all other blocks. Each pair
has two extensions of each color by the exterior counts.

## The sharp ninety for a balanced component

In a partial proper three-coloring on twelve points as in
[the fourth-color test](Separated-Four.md#the-test), suppose
the misses are pairwise intersecting. Give them color 4.
If **any connected component** of rainbow four-sets has all
exterior parts of size at least two, then there are at least
90 misses. No six-set coverage assumption is needed.

Apply the theorem with $c=4$. If color 4 is paired, there are
ten triples of color 4 in its block. Each can be joined to
any selection in the remaining blocks to give a miss, providing
at least $10\cdot 9=90$. If color 4 is single and there is
a pair elsewhere, its three possible two-point extensions
give $3\cdot15\cdot3=135$ misses. If all four are single,
we have precisely the setting of the
[nine further misses](Separated-Four.md#nine-further-misses)
argument, starting from the 81 product extensions. That
argument uses no parity once the product is given.

Thus fewer than 90 misses force an exterior singleton
somewhere in **every** rainbow component. In the paired case
equality requires a six-set with the indicated pair counts,
and two independent three-point blocks. All 90 misses are
then determined by the ten triples of color 4 in the six-set.
